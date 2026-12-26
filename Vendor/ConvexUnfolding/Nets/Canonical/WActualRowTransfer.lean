module

public import ConvexUnfolding.Nets.Canonical.WActualFieldBounds
public import ConvexUnfolding.Nets.Canonical.RowMargin
public import ConvexUnfolding.Nets.PropW.SlotsB

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Stability of the physical row margins at the selected guard heights

All encoded A and B rows in the zero-normalized W run have positive
first-order margins at the actual reference heights. Physical development
and coverage of the comparison pairs are separate geometric obligations.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

private theorem w_delta_row (fc : Nat → Tri3) (D : Nat → Nat → Point Rat) (ε : Rat)
    (he : 0≤ε) (hd : NB D (power 20000*ε)) (c : Nat) :
    (rowC fc D c).abs≤power 30000*ε := by
  let M := power 20000*ε
  have hM : 0≤M := Rat.mul_nonneg (power_nonneg _) he
  have hdiff (a i b j : Nat) : n1 (sub (cpt fc a i) (cpt fc b j))≤2*power 800 := by
    have h := n1_sub_le (cpt fc a i) (cpt fc b j)
    have := w_flat_point_bound fc a i
    have := w_flat_point_bound fc b j
    grind
  have hh := rowVal_bound fc D M hd (dA c) (dB c) (dI c) (dJ c) (dAf c) (dK c) (dSg c)
  let f := if dAf c=0 then dA c else dB c
  have he1 := hdiff f ((dK c+1)%3) f (dK c)
  have he2 := hdiff (dB c) (dJ c) (dA c) (dI c)
  have hb : 2*M*(n1 (sub (cpt fc f ((dK c+1)%3)) (cpt fc f (dK c)))+
    n1 (sub (cpt fc (dB c) (dJ c)) (cpt fc (dA c) (dI c))))≤2*M*(4*power 800) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
  have hc : 2*power 20000*(4*power 800)≤power 30000 := by decide +kernel
  have hh' := Rat.mul_le_mul_of_nonneg_right hc he
  exact Rat.le_trans hh (Rat.le_trans hb (by dsimp only [M] at *; grind))

private theorem w_virtual_axes : vrListA.all (fun v => decide (n1 (vrQ v)≤power 800))=true := by
  decide +kernel

private theorem w_delta_virtual (D : Nat → Nat → Point Rat) (ε : Rat) (he : 0≤ε)
    (hd : NB D (power 20000*ε)) (v : VRow) (hv : v∈vrListA) :
    (vrC D v).abs≤power 30000*ε := by
  let M := power 20000*ε
  have hM : 0≤M := Rat.mul_nonneg (power_nonneg _) he
  have hq : n1 (vrQ v)≤power 800 := of_decide_eq_true (List.all_eq_true.mp w_virtual_axes v hv)
  have hdif : n1 (sub (D v.2.1 v.2.2.2.1) (D v.1 v.2.2.1))≤2*M := by
    have h := n1_sub_le (D v.2.1 v.2.2.2.1) (D v.1 v.2.2.1)
    have h1 : n1 (D v.2.1 v.2.2.2.1)≤M := hd _ _
    have h2 : n1 (D v.1 v.2.2.1)≤M := hd _ _
    grind
  have h := compRow_bound (vrQ v) (0,0) (0,0) _ (2*M) (by rw [n1_zero_pt]; grind) hdif
  rw [n1_zero_pt,Rat.add_zero] at h
  have hs := Rat.mul_le_mul_of_nonneg_left hq (show 0≤2*M by grind)
  have hc : 2*power 20000*power 800≤power 30000 := by decide +kernel
  have hb := Rat.mul_le_mul_of_nonneg_right hc he
  exact Rat.le_trans h (Rat.le_trans hs (by dsimp only [M] at *; grind))

private theorem w_keep_margin (x : W) (hT : 1≤srcT x) (a δ : Rat)
    (ha : rowMargin (srcT x)≤a) (he : δ.abs≤power 30000*Perturb.heightError (srcN x) (srcT x)) :
    rowMargin (srcT x)/2<a+δ := by
  have hn := (Perturb.heightError_bounds (srcN x) (srcT x) hT).1
  have hnum : 2*power 30000≤power 60000 := by decide +kernel
  have hc := Rat.mul_le_mul_of_nonneg_right hnum hn
  have hb := Perturb.heightError_margin (srcN x) (srcT x) hT
  have := neg_abs_le δ
  grind

theorem w_actual_row_margin (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (fc : Nat → Tri3) (dep : Nat → Nat)
    (ss : List Step) (hs : ∀ s∈ss, wBoundStep fc dep s=true) (c : Nat)
    (hc : rowMargin (srcT x)≤rowC fc (fieldAt fc ss (hgt (wParameters x o))) c) :
    rowMargin (srcT x)/2<rowC fc (fieldAt fc ss (wSelectedHeight x o)) c := by
  have hT : 1≤srcT x := by rw [Interface.srcT_of_parse hx]; exact ReliefSelection.sourceT_pos src hx
  have hn := (Perturb.heightError_bounds (srcN x) (srcT x) hT).1
  rw [fieldAt_perturb fc ss (hgt (wParameters x o)) (wSelectedHeight x o),rowC_add]
  exact w_keep_margin x hT _ _ hc
    (w_delta_row fc _ _ hn (w_actual_field_budget H x src hx o hr fc dep ss hs) c)

theorem w_actual_pure_b (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (ch : List Nat) (hm : ch∈rpB) (c : Nat) (hc : c∈ch) :
    rowMargin (srcT x)/2<rowC fcB (fieldAt fcB stepsB (wSelectedHeight x o)) c :=
  w_actual_row_margin H x src hx o hr fcB wDepthB stepsB w_step_B c (rowsB_lower (wParameters x o) ch hm c hc)

theorem w_actual_virtual_margin (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (v : VRow) (hv : v∈vrListA)
    (hm : rowMargin (srcT x)≤vrC (fieldAt fcA stepsA (hgt (wParameters x o))) v) :
    rowMargin (srcT x)/2<vrC (fieldAt fcA stepsA (wSelectedHeight x o)) v := by
  have hT : 1≤srcT x := by rw [Interface.srcT_of_parse hx]; exact ReliefSelection.sourceT_pos src hx
  have hn := (Perturb.heightError_bounds (srcN x) (srcT x) hT).1
  rw [fieldAt_perturb fcA stepsA (hgt (wParameters x o)) (wSelectedHeight x o),vrC_add]
  exact w_keep_margin x hT _ _ hm
    (w_delta_virtual _ _ hn (w_actual_field_budget H x src hx o hr fcA wDepthA stepsA w_step_A) v hv)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_actual_row_margin
#print axioms ConvexUnfolding.SectionJ.Canonical.w_actual_pure_b
#print axioms ConvexUnfolding.SectionJ.Canonical.w_actual_virtual_margin
