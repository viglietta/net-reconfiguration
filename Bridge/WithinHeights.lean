import Bridge.WithinGauge
import Bridge.EmitFixedError
import ConvexUnfolding.Nets.Canonical.WProfileB

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

open SingleCut
open Chain.Cuts hiding Table
open SectionI.Interface SectionC.DyadicBounds
variable {n : Nat} (I : Instance n) (p q H : Nat)

def θ (i : Nat) :=
  if i = 4 then (Chain.Patch.point I.problem p q .first).z
  else FixedReference.slot (FixedReference.J I) (Padded.T I.problem) i

theorem at_slot (i : Nat) (hi : i < 4) :
    θ I p q i = FixedReference.slot (FixedReference.J I) (Padded.T I.problem) i := by
  rw [θ,ite_eq_right (by omega : i ≠ 4)]

theorem fourth : θ I p q 3 = 1/(Padded.T I.problem:Rat) := rfl

private theorem compact : labT.all (fun row => row.all fun j => decide (j ≤ 901)) = true := by
  decide +kernel

theorem compact_label (i : Nat) : labOf i ≤ 901 := by
  let row := labT.getD (i/64) []
  have good : row.all (fun j => decide (j ≤ 901)) = true := by
    by_cases h : i/64 < labT.length
    · exact List.all_eq_true.mp compact _ (CanB.getD_mem' _ _ _ h)
    · simp [row,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]
  change row.getD (i%64) 0 ≤ 901
  by_cases h : i%64 < row.length
  · exact of_decide_eq_true (List.all_eq_true.mp good _ (CanB.getD_mem' _ _ _ h))
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]

abbrev ε := Perturb.heightError (Padded.count I.problem) (Padded.T I.problem)
abbrev idealField (w : Table) := fieldAt w.fc w.steps (hgt (θ I p q))

variable {I p q} {L : Nat} (fine : Chain.Precision I.problem p q L)
include fine

theorem measured (i : Nat) :
    (heights I p q H i).abs ≤ 4 ∧
    (heights I p q H i - hgt (θ I p q) i).abs ≤ ε I := by
  unfold heights altitude
  by_cases h : labOf i = 901
  · rw [ite_eq_left h,w_source_height_eq _ _ h]
    change _ ∧ ((_ - (Chain.Patch.point I.problem p q .first).z):Rat).abs ≤ _
    rw [Rat.sub_self,Rat.abs_zero]
    exact ⟨(source_box fine .first).2.2,
      (Perturb.heightError_bounds _ _ (LoadScale.positive _ _ _)).1⟩
  have hi : labOf i < 901 := Nat.lt_of_le_of_ne (compact_label i) h
  rw [ite_eq_right h,w_fixed_height_eq (θ I p q) _ (fun _ _ => rfl) _ hi]
  exact fixed_error I H _ hi _ (at_slot I p q)

def diff (w : Table) (I : Instance n) (p q H : Nat) :=
  fieldRun w.fc (fun s => sub (zOf w.fc (heights I p q H) s)
    (zOf w.fc (hgt (θ I p q)) s)) w.steps zeroF

theorem budget (w : Table) : NB (diff w I p q H) (power 20000 * ε I) := by
  have bound := Perturb.heightError_bounds (Padded.count I.problem) (Padded.T I.problem)
    (LoadScale.positive _ _ _)
  intro f k
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right (w_cap_le w.depth f) bound.1)
  unfold diff
  apply w_depth_run w.fc w.depth _ _ bound.1 w.steps zeroF
  · intro s hs
    exact ⟨w.control s hs,w_ratio_error _ _ _ bound.1 bound.2.1
      (fun i => (measured H fine i).1) (fun i _ => (measured H fine i).2)
      w.fc w.depth s (w.control s hs)⟩
  · intro g j
    rw [zeroF,n1_zero_pt]
    exact Rat.mul_nonneg (power_nonneg _) bound.1

end
end Bridge.Forward.Within
