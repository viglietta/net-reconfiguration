import Bridge.ChainUpperReach

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding ConnectedDevelopment
open SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.FwdA
open SectionJ.Development
open RationalArea (Q3)
open GuardOrder (label)
open SingleCut

noncomputable section
set_option maxHeartbeats 700000

def Placed (D : BinaryTarget.Data) (M : Mesh) (mask : List Bool) (P : Nat → Q3)
    (Lay : Nat → Triangle Rat) (i : Nat) :=
  ∀ k, corner (originalLayout (traversal M mask) Lay i) k = Holonomy.pos P (label D i k)

def Directed (D : BinaryTarget.Data) (P : Nat → Q3) (i x y : Nat) : Prop :=
  ∃ k l, k ≠ l ∧ label D i k = x ∧ label D i l = y ∧
    0 < orient (Holonomy.pos P x) (Holonomy.pos P y) (Holonomy.pos P (label D i (remaining k l)))

theorem remaining_symm (a b : Fin 3) : remaining a b = remaining b a := by
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl <;> decide

private theorem flip (x y z : Point Rat) (h : 0 < orient x y z) : orient y x z < 0 := by
  unfold orient at *
  grind

theorem face_position (P : Nat → Q3) (D : BinaryTarget.Data) (i : Nat) (k : Fin 3) :
    corner (Holonomy.tri P (label D) i) k = Holonomy.pos P (label D i k) := by
  rcases fin3_cases k with rfl|rfl|rfl <;> rfl

variable {ι : Type} {d : Problem ι} {D : BinaryTarget.Data} {M : Mesh}
    {p q i j x y : Nat} {mask : List Bool} {H : Nat → Rat}
    {X Lay : Nat → Triangle Rat} {V : Nat → Fin 3 → Point Rat} {s B : Rat}
    (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask))
    (frame : InFrame d D M mask p q H X Lay V s B)
include reg route

theorem placed_iff (P : Nat → Q3) (Lay : Nat → Triangle Rat) (hi : i < M.faces.length) :
    Placed D M mask P Lay i ↔ ∀ k,
      let j := sourceToOrder (traversal M mask) i
      corner (Lay j) k = Holonomy.pos P (labs D M mask j k) := by
  let j := sourceToOrder (traversal M mask) i
  let o := (visitAt (traversal M mask) j).order
  have at_corner (a : Fin 3) :
      corner (originalLayout (traversal M mask) Lay i) a = corner (Lay j) (o.inverse.index a) :=
    corner_permute _ _ _
  have name (a : Fin 3) : labs D M mask j (o.inverse.index a) = label D i a :=
    GuardTree.name reg.mesh route i hi a
  constructor
  · intro h k _
    have key := (at_corner (o.index k)).symm.trans ((h _).trans (congrArg (Holonomy.pos P) (name _).symm))
    rw [index_inverse] at key
    exact key
  · intro h k
    rw [at_corner,← name]
    exact h _

include frame

theorem placed_column (i : Nat) (hi : i ∈ reg.join.patch.faces) :
    Placed D M mask (points d p q H) Lay i := by
  apply (placed_iff reg route _ _ (ExteriorRoute.patch_bound reg.join reg.attachment hi)).mpr
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
  exact frame.exact_corner f hf

theorem step_placed (edge : Adjacent M mask i j) (hj : j < M.faces.length)
    (left : Directed D (points d p q H) i x y)
    (right : Directed D (points d p q H) j y x)
    (h : Placed D M mask (points d p q H) Lay i) :
    Placed D M mask (points d p q H) Lay j := by
  obtain ⟨a,b,ab,ax,by',area₁⟩ := left
  obtain ⟨e,c,ec,ey,cx,area₂⟩ := right
  have ac := ax.trans cx.symm
  have be := by'.trans ey.symm
  let P := points d p q H
  let A := originalLayout (traversal M mask) Lay
  let T := Holonomy.tri P (label D) j
  have mesh := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  obtain ⟨place,opp⟩ := original_tree_geometry M mask _ mesh route Lay
    frame.reference.1 frame.reference.2.2
  have zero : FieldGluedMask M mask (fun _ _ => (0,0)) := fun _ _ _ => ⟨rfl,rfl⟩
  have opposite := GuardHinge.opposite reg.mesh mesh place zero opp edge ab ec.symm ac be
  have own (k : Fin 3) : corner T k = Holonomy.pos P (label D j k) := face_position P D j k
  have metric (k l : Fin 3) :
      sq (sub (corner (A j) l) (corner (A j) k)) =
      sq (sub (corner T l) (corner T k)) := by
    rw [own,own,← GuardTree.name reg.mesh route j hj,← GuardTree.name reg.mesh route j hj]
    simp only [A,originalLayout,corner_permute]
    exact frame.reference.2.1 _ (GuardTree.limit route j hj) _ _
  have eq : A j = T := by
    apply placed_triangle_unique _ _ c e ec.symm _ _ metric
      (corner (A i) (remaining a b)) opposite
    · rw [own,own,own,cx,ey,remaining_symm c e]
      change Opposite _ _ (corner (originalLayout _ _ _) _) _
      rw [h]
      exact .inl ⟨area₁,flip _ _ _ area₂⟩
    · rw [← (GuardHinge.agree reg.mesh mesh place zero edge ac).1,h,own,ac]
    · rw [← (GuardHinge.agree reg.mesh mesh place zero edge be).1,h,own,be]
  intro k
  exact (congrArg (fun t => corner t k) eq).trans (own k)

end
end Bridge.Chain.Cuts
