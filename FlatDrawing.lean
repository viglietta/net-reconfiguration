import FlatFaces

namespace NetSpace.Triangle.Input.Model
open Bloom Spatial Search Atlas ConvexUnfolding TriangleSemantics RationalTriangleTransfer
open MaskAdapter RationalTreeDevelopment ConnectedDevelopment SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong MeshGlue
set_option maxHeartbeats 700000
noncomputable section
variable {x : Input} {d : Solid x.n} {a : x.Cut} (h : Model x d a)
include h

private theorem link {i j : Nat} (hi : i < x.mesh.faces.length) (hj : j < x.mesh.faces.length)
    (adj : Adjacent x.mesh (Bridge.hinges a) i j) :
    ∃ t, (d.tree.parent t = x.fid i ∧ t.succ = x.fid j) ∨
      (d.tree.parent t = x.fid j ∧ t.succ = x.fid i) := by
  apply (h.links _ _).mp
  rwa [x.index_eq hi,x.index_eq hj]

theorem place_corner {i j : Nat} (hi : i < x.mesh.faces.length) (hj : j < x.mesh.faces.length)
    (k l : Fin 3) (edge : Adjacent x.mesh (Bridge.hinges a) i j)
    (eq : spatialCorner (faceAt x.mesh i).triangle k = spatialCorner (faceAt x.mesh j).triangle l)
    (s : Fin x.n → Time) :
    place d s (x.fid i) (x.vertex (x.fid i) k) =
      place d s (x.fid j) (x.vertex (x.fid j) l) := by
  let p : d.Point := ⟨_,_,h.corner_mem (x.fid i) k⟩
  let q : d.Point := ⟨_,_,h.corner_mem (x.fid j) l⟩
  have e : p.p = q.p := by
    change x.vertex (x.fid i) k = x.vertex (x.fid j) l
    rw [vertex,vertex,triangle,triangle,x.index_eq hi,x.index_eq hj,eq]
  rcases h.link hi hj edge with ⟨t,⟨r,u⟩|⟨r,u⟩⟩
  · exact (d.shared_place s q p ⟨e.symm,t,u.symm,r.symm⟩).symm
  · exact d.shared_place s p q ⟨e,t,u.symm,r.symm⟩

theorem joins : MaskGlued x.mesh (Bridge.hinges a) (x.drawing d) := by
  intro i hi retained
  let e := edgeAt x.mesh i
  have adj : Adjacent x.mesh (Bridge.hinges a) e.face0 e.face1 :=
    ⟨i,hi,retained,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨u,v,_,_,_,l,r⟩ := (BinaryTarget.meshFromData_valid _ _ x.good).2.2 i hi
  have shared (k m : Fin 3)
      (eq : spatialCorner (faceAt x.mesh e.face0).triangle k =
        spatialCorner (faceAt x.mesh e.face1).triangle m) :
      corner (x.drawing d e.face0) k = corner (x.drawing d e.face1) m := by
    rw [drawing,drawing,plane_corner,plane_corner]
    exact (Atlas.contact d (h.corner_mem _ _) (h.corner_mem _ _)).mpr
      (h.place_corner u v k m adj eq allFlat)
  exact ⟨shared _ _ l, shared _ _ r⟩

theorem apart (i j : Nat) (hi : i < x.mesh.faces.length) (hj : j < x.mesh.faces.length)
    (adj : Adjacent x.mesh (Bridge.hinges a) i j) :
    InteriorsDisjoint (x.drawing d i) (x.drawing d j) := by
  rintro p ⟨u,v⟩
  obtain ⟨s,hs,rfl⟩ := (h.image (x.fid i) p).mp u
  obtain ⟨t,ht,eq⟩ := (h.image (x.fid j) _).mp v
  have same := (Atlas.contact d hs.1 ht.1).mp eq
  have diff (k : Fin x.n) : k.succ ≠ d.tree.parent k := by
    intro h
    have e := d.tree.step k
    rw [h] at e
    have q := congrArg List.length e
    simp at q
  rcases h.link hi hj adj with ⟨k,⟨r,u⟩|⟨r,u⟩⟩
  · rw [← r, ← u] at same
    rw [← r] at hs
    rw [← u] at ht
    exact Atlas.separated d k ht hs (diff k) same.symm
  · rw [← r, ← u] at same
    rw [← r] at ht
    rw [← u] at hs
    exact Atlas.separated d k hs ht (diff k) same

theorem weak : PairwiseDisjoint x.mesh.faces.length (x.drawing d) ↔
    d.motion.Clear (time.rest (flat x.n)) := by
  constructor
  · intro dis p q inside touch
    change d.interior p q at inside
    have ne : p.face.val ≠ q.face.val := fun e => inside.1 (Fin.ext e)
    have sep := dis _ _ (x.face_lt p.face) (x.face_lt q.face) ne
    rw [drawing_val,drawing_val] at sep
    exact sep (plot d p.face p.p) ⟨(h.image _ _).mpr ⟨p.p,inside.2.1,rfl⟩,
      (h.image _ _).mpr ⟨q.p,inside.2.2,(Atlas.contact d p.mem q.mem).mpr touch⟩⟩
  · intro clear i j hi hj ne
    rintro p ⟨u,v⟩
    obtain ⟨s,hs,rfl⟩ := (h.image (x.fid i) p).mp u
    obtain ⟨t,ht,eq⟩ := (h.image (x.fid j) _).mp v
    have different : x.fid i ≠ x.fid j := by
      intro e
      apply ne
      rw [← x.index_eq hi, ← x.index_eq hj,e]
    exact clear ⟨_,_,hs.1⟩ ⟨_,_,ht.1⟩ ⟨different,hs,ht⟩ ((Atlas.contact d hs.1 ht.1).mp eq)

end
end NetSpace.Triangle.Input.Model
