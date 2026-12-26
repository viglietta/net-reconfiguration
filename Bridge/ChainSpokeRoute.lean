import Bridge.ChainReady

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding ConnectedDevelopment
open SectionI SectionI.H1Cert SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.FwdA
open SectionJ.Fib (RefTreeGeometry)
open SectionJ.Development
open Patch ColumnFaces SingleCut

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {p q L : Nat} {D : BinaryTarget.Data} {M : Mesh}
  {mask : List Bool} {H : Nat → Rat}
  {X Lay : Nat → Triangle Rat} {V : Nat → Fin 3 → Point Rat} {s B : Rat}
  {external : Nat → List Nat} {fallback : Nat → Nat → Nat}

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
  (route : RouteValid M mask (traversal M mask))
  (frame : InFrame d D M mask p q H X Lay V s B)

include reg route frame

theorem hinge_velocity {i j : Nat} (hi : i < M.faces.length) (hj : j < M.faces.length)
    (edge : Adjacent M mask i j) {a b : Fin 3} {x : Nat}
    (left : GuardOrder.label D i a = x) (right : GuardOrder.label D j b = x) :
    let v := uOf (labs D M mask) V
    let num := sourceToOrder (traversal M mask)
    v (num i) x = v (num j) x := by
  intro v num
  have mesh := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  have place := (original_tree_geometry M mask _ mesh route Lay frame.reference.1 frame.reference.2.2).1
  have glue := GuardTree.pull_glue route (fun k lo up => (frame.reference.1 k lo up).1) frame.field.1
  have read (f : Nat) (hf : f < M.faces.length) (k : Fin 3)
      (eq : GuardOrder.label D f k = x) :
      v (num f) x = GuardTree.restore (traversal M mask) V f k := by
    have lab : labs D M mask (num f)
        ((visitAt (traversal M mask) (num f)).order.inverse.index k) = x :=
      (GuardTree.name reg.mesh route _ hf k).trans eq
    rw [← lab]
    exact uOf_corner _ _ _ (distinct_corners reg.mesh route _ (GuardTree.limit route f hf)) _
  exact (read i hi a left).trans ((GuardHinge.agree reg.mesh mesh place glue edge
    (left.trans right.symm)).2.trans (read j hj b right).symm)

theorem hinge_at {f g : Column.Triangle}
    (edge : Dual.Adj Column.corner (reg.full.kept mask) (Column.build (Sequence.flags d)).faces f g)
    {x : Nat} (fx : Column.corner f x) (gx : Column.corner g x) :
    let v := uOf (labs D M mask) V
    v (addr D M mask f) x = v (addr D M mask g) x := by
  obtain ⟨_,order⟩ := reorders reg
  have atFace (h : Column.Triangle) (mem : (Column.build (Sequence.flags d)).faces h)
      (hit : Column.corner h x) : ∃ a, GuardOrder.label D (RegisteredPatch.num D id h) a = x := by
    have z : ∃ k, ids h k = x := by
      rcases hit with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    obtain ⟨k,e⟩ := z
    exact ⟨_,((order h mem).2 k).trans e⟩
  obtain ⟨a,ha⟩ := atFace f edge.1 fx
  obtain ⟨b,hb⟩ := atFace g edge.2.1 gx
  exact hinge_velocity reg route frame (order f edge.1).1 (order g edge.2.1).1
    (mesh_hinge reg edge) ha hb

theorem route_glued (fine : Precision d p q L)
    {v w : Nat} (hv : Here d v) (hw : w ∈ neighbors d p q external v)
    (kept : reg.full.kept mask v w) :
    let u := uOf (labs D M mask) V
    let ℓ := lookup (Sequence.flags d) (addr D M mask) fallback
    u (ℓ v w) v = u (ℓ w v) v ∧ u (ℓ v w) w = u (ℓ w v) w := by
  obtain ⟨ne,f,hf,g,hg,diff,a,b,_⟩ := link (t:=table d H V external fallback) fine hv hw
  obtain ⟨x,y⟩ := endpoints a
  obtain ⟨y',x'⟩ := endpoints b
  have edge : Dual.Adj Column.corner (reg.full.kept mask)
      (Column.build (Sequence.flags d)).faces f g :=
    ⟨(face_iff _ _).mp hf,(face_iff _ _).mp hg,diff,v,w,ne,x,y,x',y',kept⟩
  dsimp only
  rw [lookup_face _ _ _ _ hf _ _ a,lookup_face _ _ _ _ hg _ _ b]
  exact ⟨hinge_at reg route frame edge x x',hinge_at reg route frame edge y y'⟩

end
end Bridge.Chain.Cuts
