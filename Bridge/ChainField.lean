import Bridge.ChainProjection
import ConvexUnfolding.Nets.TheoremT.ReferenceField

namespace Bridge.Chain.Cuts
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.SectionI TheoremT Fib.CT Fib.RT PropW
open ConvexUnfolding.SectionJ.TheoremT (input_parent_lt hinge_sq_ne)
open ConvexUnfolding.DeterministicTreeChecker (parent left right)
open Lean.Grind

variable {D : BinaryTarget.Data} {M : Mesh} {mask : List Bool}

def coeff (Lay : Nat → Triangle Rat) (i : Nat) :=
  zOf (sub (Lay i).b (Lay i).a) (sub (Lay i).c (Lay i).a)

def rate (Lay : Nat → Triangle Rat) (H : Nat → Fin 3 → Rat) (i : Nat) :=
  etaOf (sub (Lay i).b (Lay i).a) (sub (Lay i).c (Lay i).a)
    (H i 1-H i 0) (H i 2-H i 0)

def calculate (M : Mesh) (mask : List Bool) (Lay : Nat → Triangle Rat)
    (H : Nat → Fin 3 → Rat) :=
  let tree := trIn M mask
  dilate (kappaRoot Lay H) Lay (tfield (trF M mask) (parent tree) (left tree) (right tree)
    Lay (coeff Lay) (rate Lay H))

theorem labels_glued (D : BinaryTarget.Data) (mesh : MeshValid M)
    (route : RouteValid M mask (traversal M mask)) (i : Nat) (lo : 0 < i) (hi : i < trF M mask) :
    let tree := trIn M mask
    let lab := labs D M mask
    lab i 0 = lab (parent tree i) (left tree i) ∧
    lab i 1 = lab (parent tree i) (right tree i) := by
  have valid : DeterministicTreeChecker.InputValid (trIn M mask) :=
    records_valid M mask _ mesh route
  have link := valid.2.2 i lo hi
  unfold DeterministicTreeChecker.LinkValid at link
  dsimp only [labs,labT]
  rw [← link.2.2.1,← link.2.2.2]
  exact ⟨rfl,rfl⟩

theorem field (D : BinaryTarget.Data) (mesh : MeshValid M)
    (route : RouteValid M mask (traversal M mask))
    (Lay : Nat → Triangle Rat) (z : Nat → Rat)
    (glue : TreeGlued (trF M mask) (parent (trIn M mask)) (left (trIn M mask))
      (right (trIn M mask)) Lay)
    (nonzero : ∀ i, i < trF M mask → Nondegenerate (Lay i)) :
    let H := fun i k => z (labs D M mask i k)
    let tree := trIn M mask
    FirstOrderField (trF M mask) (parent tree) (left tree) (right tree) Lay H
      (calculate M mask Lay H) := by
  intro H tree
  have valid : DeterministicTreeChecker.InputValid tree := records_valid M mask _ mesh route
  have root : 0 < trF M mask := by rw [trF_eq]; exact route.2.2.1
  have ratios (i : Nat) (hi : i < trF M mask) : HasRatio (Lay i) (coeff Lay i) :=
    zOf_ratio _ _ _ (hinge_sq_ne _ (nonzero i hi))
  have safe (i : Nat) (lo : 0 < i) (hi : i < trF M mask) :
      sq (wf (parent tree) (left tree) (right tree) (coeff Lay) i) ≠ 0 := by
    have eq := hinge_recurrence _ _ _ _ _ _ glue ratios i lo hi
    have nz : sq (hingeVec Lay i) ≠ 0 := hinge_sq_ne _ (nonzero i hi)
    intro bad
    apply nz
    unfold wf at bad
    rw [eq,sq_cmul,bad,Rat.zero_mul]
  apply tfield_firstOrder _ _ _ _ _ (coeff Lay) (rate Lay H) H (input_parent_lt tree valid)
    glue ratios safe _ (hinge_sq_ne _ (nonzero 0 root))
  · intro i hi
    have h := etaOf_ratioEqs (sub (Lay i).b (Lay i).a) (sub (Lay i).c (Lay i).a)
      (H i 0) (H i 1-H i 0) (H i 2-H i 0) (hinge_sq_ne _ (nonzero i hi)) (nonzero _ hi)
    rw [show H i 0 + (H i 1-H i 0) = H i 1 by grind only,
      show H i 0 + (H i 2-H i 0) = H i 2 by grind only] at h
    exact h
  · intro i lo hi
    obtain ⟨a,b⟩ := labels_glued D mesh route i lo hi
    exact ⟨congrArg z a,congrArg z b⟩

end Bridge.Chain.Cuts
