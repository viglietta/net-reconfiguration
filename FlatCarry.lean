import FlatDrawing
import RouteLocal

namespace NetSpace.Triangle.Input
open Bloom Spatial Search Atlas ConvexUnfolding TriangleSemantics RationalTriangleTransfer
open MaskAdapter RationalTreeDevelopment ConnectedDevelopment SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong MeshGlue
set_option maxHeartbeats 700000
noncomputable section
variable {x : Input} {d : Solid x.n} {a : x.Cut}

open ClosedContact
def coordinate (x : Input) (d : Solid x.n) (s : Fin x.n → Time) (v : Nat × Nat) :=
  place d s (x.fid v.1) (x.vertex (x.fid v.1) (fin3 v.2))

namespace Model
variable (h : Model x d a)
include h

theorem track (s : Fin x.n → Time) {i j}
    (walk : MeshIdentified x.mesh (Bridge.hinges a) i j) :
    x.coordinate d s i = x.coordinate d s j := by
  induction walk with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ u v => exact u.trans v
  | left i hi kept =>
    obtain ⟨f,g,_,_,_,l,_⟩ := (BinaryTarget.meshFromData_valid _ _ x.good).2.2 i hi
    simp only [coordinate,fin3_val]
    exact h.place_corner f g _ _ ⟨i,hi,kept,.inl ⟨rfl,rfl⟩⟩ l s
  | right i hi kept =>
    obtain ⟨f,g,_,_,_,_,r⟩ := (BinaryTarget.meshFromData_valid _ _ x.good).2.2 i hi
    simp only [coordinate,fin3_val]
    exact h.place_corner f g _ _ ⟨i,hi,kept,.inl ⟨rfl,rfl⟩⟩ r s

theorem carried {f g : x.Face} {k : Fin 3}
    (yes : meshGlueB x.mesh (Bridge.hinges a) f.val g.val k.val = true) (s : Fin x.n → Time) :
    place d s f (x.vertex f k) = place d s g (x.vertex f k) := by
  obtain ⟨l,_,walk⟩ := (GluedPart.meshGlueB_iff _ _ (BinaryTarget.meshFromData_valid _ _ x.good)
    _ _ _ (x.face_lt f) (x.face_lt g) k.isLt).mp yes
  have w := h.track s walk
  have z := h.track (time.rest (folded x.n)) walk
  simp only [coordinate,fid_val,fin3_val] at w z
  have ini (i : x.Face) (u) : place d (time.rest (folded x.n)) i u = u := d.action.folded_place _ _
  rw [ini,ini] at z
  rwa [← z] at w

theorem transport {f g : x.Face} {b c e : ℝ} (s : b+c+e=1)
    (good : ∀ k : Fin 3, meshGlueB x.mesh (Bridge.hinges a) f.val g.val k.val = false →
      pick k b c e = 0) (t : Fin x.n → Time) :
    place d t f (x.bary f b c e) = place d t g (x.bary f b c e) := by
  have eq (k : Fin 3) :
      pick k b c e • place d t f (x.vertex f k) =
        pick k b c e • place d t g (x.vertex f k) := by
    cases q : meshGlueB x.mesh (Bridge.hinges a) f.val g.val k.val with
    | false => simp only [good k q,zero_smul]
    | true => rw [h.carried q t]
  change place d t f (mix b c e (x.vertex f 0) (x.vertex f 1) (x.vertex f 2)) =
    place d t g (mix b c e (x.vertex f 0) (x.vertex f 1) (x.vertex f 2))
  rw [place_mix _ _ _ _ _ _ s,place_mix _ _ _ _ _ _ s]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (eq 0) (eq 1)) (eq 2)

theorem glued {f g : x.Face} {u v : V} (hu : d.onFace f u) (hv : d.onFace g v)
    (same : place d allFlat f u = place d allFlat g v)
    (mark : ContactGlued (x.planar d f) (x.planar d g)
      (fun k => meshGlueB x.mesh (Bridge.hinges a) f.val g.val k.val)) :
    d.Glued ⟨f,u,hu⟩ ⟨g,v,hv⟩ := by
  have coincide := (contact d hu hv).mpr same
  obtain ⟨b,c,e,bp,cp,ep,s,pos,good⟩ := mark _ ((h.boundary f _).mpr ⟨_,hu,rfl⟩)
    ((h.boundary g _).mpr ⟨_,hv,coincide⟩)
  rw [x.plane_comb _ _ _ _ _ s] at pos
  have mem := (h.closed f _).mpr ⟨b,c,e,bp,cp,ep,s,rfl⟩
  have ueq := place_inj d _ f ((contact d hu mem).mp pos)
  have veq : v = x.bary f b c e := by
    apply place_inj d allFlat g
    rw [← same,ueq]
    exact h.transport s good allFlat
  have always (t : Fin x.n → Time) : place d t f u = place d t g v := by
    rw [ueq,veq]; exact h.transport s good t
  by_contra no
  obtain ⟨i,cross⟩ := Solid.breaker (s:=flat x.n) (p:=⟨_,_,hu⟩) (q:=⟨_,_,hv⟩) same no
  exact cross (flat x.n) same (always _)

end Model
end
end NetSpace.Triangle.Input
