module

public import ConvexUnfolding.Nets.Tables.H1ActualCurvature
public import ConvexUnfolding.Nets.TheoremT.S6
public import ConvexUnfolding.Nets.Fibers.CutHolonomy
public import ConvexUnfolding.Nets.Fibers.H2Assembly

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The guard scale has a uniform lower bound on each parsed input. After moving
the evaluation point a fixed distance 2^-460 along the edge, the surviving
first-order displacement exceeds the actual Theorem T row reserve.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.H1Cert (guardSpec IsHelper)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

def h1EdgeLambda : Rat := 1/power 460

theorem h1_edge_lambda_unit : 0<h1EdgeLambda ∧ h1EdgeLambda<1 := by decide +kernel

set_option maxRecDepth 20000 in
theorem h1_unit_curv_bounds : (List.range' 3 68).all
    (fun z => decide (0 ≤ h1CurvLower z) && decide (h1CurvUpper z ≤ 16))=true := by decide +kernel

set_option maxRecDepth 20000 in
theorem h1_guard_det_lower : (List.range 13).all
    (fun j => decide (1/4 ≤ (det2 (h1GuardU j) (h1GuardV j)).abs)) = true := by decide +kernel

theorem h1_actual_positive_kappa (H : W → Nat) (i : W) (src : BinarySource.Source)
    (hi : BinarySource.parse i=some src) (o : Output) (ho : Con.reference H i=some o)
    (j z : Nat) (hj : j<13) (hz : IsHelper z) :
    let lab := fun w => sourceShift (srcN i) (guardVertex (guardSpec j) w)
    let d := det2 (h1GuardU j) (h1GuardV j)
    let k := (d/d.abs)*starCurv (fun w => refP o (lab w)) (h1Star z) (fun w => refH o (lab w))
    let r := (h1GuardSign j : Rat)*h1GuardRho j (inputParameters i)
    0≤k ∧ k≤64*(r*r) := by
  intro lab d k r
  obtain ⟨a,hlo,hhi,hk⟩ := h1_actual_guard_curvature H i src hi o ho j z hj hz.1 hz.2
  have h := List.all_eq_true.mp h1_unit_curv_bounds z (List.mem_range'_1.mpr ⟨hz.1,hz.2⟩)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have hdet : 1/4≤d.abs := of_decide_eq_true
    (List.all_eq_true.mp h1_guard_det_lower j (List.mem_range.mpr hj))
  have hd : d≠0 := of_decide_eq_true (List.all_eq_true.mp h1GuardDetChecks j (List.mem_range.mpr hj))
  have habs : 0<d.abs := by grind only
  have hinv := Rat.mul_inv_cancel _ hd
  have heq : k = (r*r*a)/d.abs := by
    dsimp only [k,lab]
    rw [hk]
    simp only [Rat.div_def]
    grind
  rw [heq]
  have hr : 0≤r*r := SectionI.Fib.Asm.sqr_nonneg r
  have ha := Rat.le_trans h.1 hlo
  have hb := Rat.le_trans hhi h.2
  have hnonneg := Rat.mul_nonneg (Rat.mul_nonneg hr ha) (Rat.le_of_lt (Rat.inv_pos.mpr habs))
  refine ⟨by simpa only [Rat.div_def] using hnonneg,?_⟩
  apply Rat.le_of_mul_le_mul_right _ habs
  rw [Rat.div_mul_cancel (Rat.ne_of_gt habs)]
  have ha' := Rat.mul_le_mul_of_nonneg_left hb hr
  have hd' := Rat.mul_le_mul_of_nonneg_left hdet (Rat.mul_nonneg (by decide : (0:Rat)≤64) hr)
  grind

theorem h1_row_reserve (i : W) (src : BinarySource.Source) (hi : BinarySource.parse i=some src)
    (j : Nat) :
    let r := (h1GuardSign j : Rat)*h1GuardRho j (inputParameters i)
    TheoremT.rowGap i ≤ (r*r)/power 436 := by
  intro r
  let T : Rat := srcT i
  let N : Rat := srcN i
  let L := compressionBits (coeffHeight i)
  let b := h1GuardPower j
  have hT : 0<T := Rat.natCast_pos.mpr (ReliefSelection.Programs.srcT_pos hi)
  have hN : (1:Rat)≤N := Rat.natCast_le_natCast.mpr (show 1≤srcN i from Val.srcN_pos i src hi)
  have hp := SectionI.Fib.HSchedule.compressionBits_def (coeffHeight i)
  have hj := SectionI.Fib.HSchedule.rowGapExponent_def (coeffHeight i)
  have hb : b≤800 := by simp only [b,h1GuardPower]; split <;> decide
  have hexp : b+b+436≤863+L := by dsimp only [L]; omega
  have hpow := power_mono _ _ hexp
  have htt := Rat.mul_pos hT hT
  have hmul := Rat.mul_le_mul_of_nonneg_right hN (Rat.le_of_lt htt)
  have ha := Rat.mul_le_mul_of_nonneg_right hpow (Rat.le_of_lt htt)
  have hb' := Rat.mul_le_mul_of_nonneg_left hmul (power_nonneg (863+L))
  have hjump : power (b+b+436)*(T*T) ≤ power (863+L)*(N*(T*T)) := by grind only
  have hg : TheoremT.rowGap i ≤ 1/(power (863+L)*(N*(T*T))) :=
    Rat.le_trans (Std.min_le_right ..) (Std.min_le_left ..)
  apply Rat.le_trans hg
  have hle := SectionI.TheoremT.one_div_anti _ _ (Rat.mul_pos (power_pos _) htt) hjump
  have req : r*r = (1/T/power b)*(1/T/power b) := by
    change ((h1GuardSign j : Rat)*((1/T)/power b))*((h1GuardSign j : Rat)*((1/T)/power b))=_
    by_cases h0 : j<4 <;> simp [h1GuardSign,h0] <;> grind
  rw [req]
  rw [power_add (b+b) 436,power_add b b] at hle
  simpa only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev] using (calc
    1/(power (863+L)*(N*(T*T))) ≤ 1/((power b*power b*power 436)*(T*T)) := hle
    _ = (1/T/power b)*(1/T/power b)/power 436 := by
      simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
      grind)

theorem h1_edge_shift_reserve (q v E mass r : Rat)
    (h0 : q < -(r*r)/power 435) (hE : 0≤E) (hE' : E≤32)
    (hm : mass ≤ 68*(64*(r*r))) (hs : v=q+h1EdgeLambda*E*mass) :
    (r*r)/power 436 < -v := by
  have hr : 0≤r*r := SectionI.Fib.Asm.sqr_nonneg r
  have hlam := Rat.le_of_lt h1_edge_lambda_unit.1
  have hleft := Rat.mul_le_mul_of_nonneg_left hm (Rat.mul_nonneg hlam hE)
  have hright := Rat.mul_le_mul_of_nonneg_right hE' (Rat.mul_nonneg hlam
    (Rat.mul_nonneg (by decide : (0:Rat)≤68) (Rat.mul_nonneg (by decide : (0:Rat)≤64) hr)))
  have hfrac : h1EdgeLambda*(32*(68*64)) ≤ 1/power 435-1/power 436 := by decide +kernel
  have hscaled := Rat.mul_le_mul_of_nonneg_right hfrac hr
  simp only [Rat.div_def,Rat.one_mul] at hscaled h0 ⊢
  grind

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_row_reserve
#print axioms ConvexUnfolding.SectionJ.Registered.h1_edge_shift_reserve
