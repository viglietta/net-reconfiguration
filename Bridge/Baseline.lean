import ConvexUnfolding.Nets.PropW.BoxCert

namespace Bridge.Baseline

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionC.DyadicBounds

def trim (R : RowPoly) : RowPoly := {R with q3 := min 0 R.q3}

theorem trim_mLo (R : RowPoly) : (trim R).mLo = R.mLo := by
  have hc : min 0 (trim R).Cq = min 0 R.Cq := by
    have pos := power_nonneg 1212
    by_cases hn : R.q3 ≤ 0
    · simp only [RowPoly.Cq, trim]
      grind
    · have hp : 0 ≤ R.q3 := by grind
      have hp' := Rat.mul_nonneg hp pos
      simp only [RowPoly.Cq, trim]
      grind
  change R.K / etaMax + R.bLo + min 0 (trim R).Cq * etaMax = _
  rw [hc]
  rfl

private theorem inverse_le (J T : Nat) (hJ : 1 ≤ J) (le : J ≤ T) :
    1/(T:Rat) ≤ 1/(J:Rat) := by
  have jp : 0 < (J:Rat) := by exact_mod_cast (show 0 < J from hJ)
  have lt : (J:Rat) ≤ T := Rat.natCast_le_natCast.mpr le
  have tp : 0 < (T:Rat) := by grind
  apply Rat.le_of_mul_le_mul_right _ tp
  have hh := Rat.mul_le_mul_of_nonneg_left lt (Rat.le_of_lt (div_pos' 1 _ (by decide) jp))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt jp)] at hh
  rw [Rat.div_mul_cancel (Rat.ne_of_gt tp)]
  exact hh

theorem enlarge_window {J T : Nat} {Wv : Rat} (hJ : 1 ≤ J) (le : J ≤ T)
    (hw : WWindow T Wv) : WWindow J Wv := by
  have h := Rat.mul_le_mul_of_nonneg_left (inverse_le J T hJ le) (Rat.le_of_lt nu_pos)
  have hη : eta T ≤ eta J := by
    simp only [eta,Rat.div_def,Rat.inv_mul_rev,Rat.one_mul] at *
    grind
  exact ⟨by have := hw.1; grind, hw.2⟩

private theorem trim_eval (R : RowPoly) (t0 t1 t2 Wv a b : Rat)
    (hb : 0 ≤ b) (hle : b ≤ a) :
    (trim R).eval t0 t1 t2 a Wv ≤ R.eval t0 t1 t2 b Wv := by
  have ha : 0 ≤ a := Rat.le_trans hb hle
  have hs : b*b ≤ a*a :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hle hb)
      (Rat.mul_le_mul_of_nonneg_left hle ha)
  have down : 0 ≤ -(trim R).q3 := by
    change 0 ≤ -min 0 R.q3
    grind
  have hq : (trim R).q3 ≤ R.q3 := Std.min_le_right ..
  have h1 := Rat.mul_le_mul_of_nonneg_left hs down
  have h2 := Rat.mul_le_mul_of_nonneg_right hq (Rat.mul_nonneg hb hb)
  simp only [RowPoly.eval,trim] at h1 h2 ⊢
  grind only

theorem mixed (R : RowPoly) (hR : rowCertOK R = true) (J T : Nat) (t0 t1 t2 Wv : Rat)
    (hJ : 1 ≤ J) (le : J ≤ T) (w0 : BaselineOK J 0 t0) (w1 : BaselineOK J 1 t1)
    (w2 : BaselineOK J 2 t2) (hW : WWindow T Wv) :
    muC*(1/(T:Rat)*(1/(T:Rat))) ≤ R.eval t0 t1 t2 (1/(T:Rat)) Wv := by
  have tp : 0 < (T:Rat) := by exact_mod_cast (show 0 < T by omega)
  have ht := Rat.le_of_lt (div_pos' 1 _ (by decide) tp)
  unfold rowCertOK at hR
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hR
  rcases hR with ⟨k,lo⟩ | ⟨⟨⟨⟨⟨c,a⟩,b⟩,d⟩,kw⟩,pure⟩
  · have cert : rowCertOK (trim R) = true := by
      simp only [rowCertOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, trim_mLo]
      exact Or.inl ⟨k,lo⟩
    have bound := rowCert_sound (trim R) cert J t0 t1 t2 Wv hJ w0 w1 w2
      (enlarge_window hJ le hW)
    have order := inverse_le J T hJ le
    have hj := Rat.le_trans ht order
    have squares := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left order ht)
      (Rat.mul_le_mul_of_nonneg_right order hj)
    have μ : 0 ≤ muC := div_nonneg' _ _ (by decide) (power_pos 1997)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left squares μ)
      (Rat.le_trans bound (trim_eval R _ _ _ _ _ _ ht order))
  · rw [row_pure R T t0 t1 t2 Wv c a b d kw]
    exact Rat.mul_le_mul_of_nonneg_right pure (Rat.mul_nonneg ht ht)

open ConvexUnfolding.SectionC.SourceRounding

def coord (i J T : Nat) : Rat :=
  floorSqrt (baselineFactor i * desired i J) (baselinePrecision T) * power 350

def effective (i : Nat) (t : Rat) : Rat :=
  baselineLambda i * (t / power 350 * (t / power 350) / baselineFactor i)

private theorem precision (T : Nat) (ht : 1 ≤ T) :
    3 / power (baselinePrecision T) ≤ 3 * (1 / power 2048) * (1 / (T:Rat)) := by
  have tp : 0 < (T:Rat) := by exact_mod_cast (show 0 < T from ht)
  have unit : (T:Rat) ≤ power (8 * ConvexUnfolding.SectionB.FiniteSchedule.bitLength T) := by
    unfold power
    exact_mod_cast two_pow_bitLength_ge T
  have size := Rat.mul_le_mul_of_nonneg_left unit (power_nonneg 2048)
  rw [← power_add] at size
  have large : 0 < power 2048 * (T:Rat) := Rat.mul_pos (power_pos _) tp
  have goal := Rat.mul_le_mul_of_nonneg_left
    (show power 2048 * (T:Rat) ≤ power (baselinePrecision T) from size)
    (div_nonneg' 3 _ (by decide) (power_pos (baselinePrecision T)))
  rw [Rat.div_mul_cancel (power_ne_zero _)] at goal
  apply Rat.le_of_mul_le_mul_right _ large
  have cancel : 3 * (1 / power 2048) * (1 / (T:Rat)) * (power 2048 * (T:Rat)) = 3 := by
    have a := power_ne_zero 2048
    have b := Rat.ne_of_gt tp
    have ia := Rat.mul_inv_cancel _ a
    have ib := Rat.mul_inv_cancel _ b
    simp only [Rat.div_def, Rat.one_mul]
    grind only
  rw [cancel]
  exact goal

private theorem radicand (i J : Nat) (hj : 1 ≤ J) :
    0 ≤ baselineFactor i * desired i J ∧
    baselineFactor i * desired i J < (1/power 351)*(1/power 351) := by
  obtain ⟨k,upper,_⟩ := baselineK_facts i
  have hm := eta_le_max J hj
  have he := eta_pos J hj
  unfold eta etaMax at hm
  unfold eta at he
  have tau : (0:Rat) ≤ baselineLoad i := by exact_mod_cast Nat.zero_le (baselineLoad i)
  have n := Rat.mul_nonneg (Rat.le_of_lt nu_pos) tau
  rw [selection_q]
  constructor
  · exact Rat.mul_nonneg (Rat.le_of_lt k) (by grind)
  · have s := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt k)
    grind

theorem rounding (i J T : Nat) (hj : 1 ≤ J) (ht : 1 ≤ T) :
    let target := nu * (baselineLoad i : Rat) + eta J
    0 ≤ target - effective i (coord i J T) ∧
    target - effective i (coord i J T) < eta T / power 60 := by
  intro target
  obtain ⟨hk,_,_,margin⟩ := baselineK_facts i
  obtain ⟨nn,small⟩ := radicand i J hj
  have unit : (1:Rat)/power 351*(1/power 351) ≤ 1 := by decide +kernel
  have err := floorSqrt_unit_error _ (baselinePrecision T) nn (by grind)
  let r := floorSqrt (baselineFactor i * desired i J) (baselinePrecision T)
  let diff := baselineFactor i * desired i J - r*r
  have kpos := div_pos' 1 _ (by decide) hk
  have ident : target - effective i (coord i J T) = diff * (1 / baselineK i) := by
    have hc : baselineFactor i ≠ 0 := Rat.ne_of_gt (factor_pos _)
    have hl : baselineLambda i ≠ 0 := Rat.ne_of_gt (lambda_pos _)
    have hp := power_ne_zero 350
    have rh : coord i J T / power 350 = r := Rat.mul_div_cancel hp
    unfold effective
    rw [rh]
    change target - _ = (baselineFactor i * (target / baselineLambda i) - r*r) * _
    unfold baselineK
    simp only [Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv, Rat.one_mul]
    have := Rat.mul_inv_cancel _ hc
    have := Rat.mul_inv_cancel _ hl
    grind
  rw [ident]
  refine ⟨Rat.mul_nonneg err.1 (Rat.le_of_lt kpos), ?_⟩
  have tp : 0 < (T:Rat) := by exact_mod_cast (show 0 < T from ht)
  have tiny : diff < 3 * (1 / power 2048) * (1 / (T:Rat)) :=
    Lean.Grind.Preorder.lt_of_lt_of_le err.2 (precision T ht)
  have one := Rat.mul_lt_mul_of_pos_right tiny kpos
  have two := Rat.mul_lt_mul_of_pos_right margin (div_pos' 1 _ (by decide) tp)
  unfold eta
  simp only [Rat.div_def, Rat.inv_mul_rev, Rat.one_mul] at one two ⊢
  grind only

theorem eta_order {J T : Nat} (hj : 1 ≤ J) (le : J ≤ T) : eta T ≤ eta J := by
  have h := Rat.mul_le_mul_of_nonneg_left (inverse_le J T hj le) (Rat.le_of_lt nu_pos)
  simp only [eta,Rat.div_def,Rat.inv_mul_rev,Rat.one_mul] at *
  grind

theorem window (i J T : Nat) (hj : 1 ≤ J) (le : J ≤ T) :
    BaselineOK J i (coord i J T) := by
  obtain ⟨lo,hi⟩ := rounding i J T hj (Nat.le_trans hj le)
  have scale := Rat.mul_le_mul_of_nonneg_right (eta_order hj le)
    (Rat.le_of_lt (Rat.inv_pos.mpr (power_pos 60)))
  change _ - eta J / power 60 < effective i (coord i J T) ∧ effective i (coord i J T) ≤ _
  simp only [Rat.div_def] at hi ⊢
  grind only

theorem actual (R : RowPoly) (hR : rowCertOK R = true) (J T : Nat) (Wv : Rat)
    (hj : 1 ≤ J) (le : J ≤ T) (hw : WWindow T Wv) :
    muC * (1/(T:Rat)*(1/(T:Rat))) ≤
    R.eval (coord 0 J T) (coord 1 J T) (coord 2 J T) (1/(T:Rat)) Wv :=
  mixed R hR J T _ _ _ Wv hj le (window 0 J T hj le) (window 1 J T hj le)
    (window 2 J T hj le) hw

theorem shifted {h J T : Nat} (hj : 1 ≤ J) (split : T = (64*h+1)*J) :
    eta J = eta T + (h:Rat)*(nu/(T:Rat)) := by
  have jpos : 0 < (J:Rat) := by exact_mod_cast (show 0 < J from hj)
  have fpos : 0 < (64:Rat)*(h:Rat)+1 := by
    have hh : (0:Rat) ≤ h := by exact_mod_cast Nat.zero_le h
    grind
  have a := Rat.ne_of_gt jpos
  have b := Rat.ne_of_gt fpos
  unfold eta
  rw [split]
  simp only [Rat.natCast_mul, Rat.natCast_add]
  norm_cast
  grind

theorem shifted_window (i : Nat) {h J T : Nat} (hj : 1 ≤ J) (split : T = (64*h+1)*J) :
    eta T - eta T / power 60 ≤
      (effective i (coord i J T) - (h:Rat)*(nu/(T:Rat))) - nu*(baselineLoad i:Rat) ∧
      (effective i (coord i J T) - (h:Rat)*(nu/(T:Rat))) - nu*(baselineLoad i:Rat) ≤ eta T := by
  have ht : 1 ≤ T := by rw [split]; exact Nat.mul_pos (by omega) hj
  obtain ⟨lo,hi⟩ := rounding i J T hj ht
  rw [shifted hj split] at lo hi
  grind only

private theorem sq_order {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) : a*a ≤ b*b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hab ha)
    (Rat.mul_le_mul_of_nonneg_right hab (Rat.le_trans ha hab))

theorem floor_mono {x y : Rat} (bits : Nat) (hx : 0 ≤ x) (hxy : x ≤ y) :
    floorSqrt x bits ≤ floorSqrt y bits := by
  have bottom := (floorSqrt_bounds x bits hx).2.1
  have top := floorSqrt_bounds y bits (Rat.le_trans hx hxy)
  let P := power bits
  have p : 0 < P := power_pos _
  let ix := Nat.sqrt ((x.num.natAbs <<< (2*bits))/x.den)
  let iy := Nat.sqrt ((y.num.natAbs <<< (2*bits))/y.den)
  have xgrid : floorSqrt x bits = (ix:Rat)/P := floorSqrt_literal x bits
  have ygrid : floorSqrt y bits = (iy:Rat)/P := floorSqrt_literal y bits
  have le : ix ≤ iy := by
    apply Classical.byContradiction
    intro h
    have hnat : iy+1 ≤ ix := by omega
    have hrat : (iy:Rat)+1 ≤ ix := by exact_mod_cast hnat
    have step : floorSqrt y bits + 1/P ≤ floorSqrt x bits := by
      rw [xgrid,ygrid]
      have scaled := Rat.mul_le_mul_of_nonneg_right hrat (Rat.le_of_lt (Rat.inv_pos.mpr p))
      simp only [Rat.div_def]
      rw [Rat.add_mul] at scaled
      exact scaled
    have nonneg : 0 ≤ floorSqrt y bits + 1/P := by
      have := top.1
      have := div_pos' 1 _ (by decide) p
      grind
    have bad := Rat.le_trans (sq_order nonneg step) (Rat.le_trans bottom hxy)
    exact Rat.not_le.mpr top.2.2 bad
  rw [xgrid,ygrid]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le)
    (Rat.le_of_lt (Rat.inv_pos.mpr p))

theorem range (i J T : Nat) (hj : 1 ≤ J) (le : J ≤ T) :
    baselineK i * power 93 / (T:Rat) ≤ coord i J T ∧ coord i J T < 1/2 := by
  have ht := Nat.le_trans hj le
  obtain ⟨nn,small⟩ := radicand i J hj
  constructor
  · have hq : baselineFactor i * desired i T ≤ baselineFactor i * desired i J := by
      rw [selection_q,selection_q]
      apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt (baselineK_facts i).1)
      have h := eta_order hj le
      unfold eta at h
      grind
    have hroot := floor_mono (baselinePrecision T) (radicand i T ht).1 hq
    exact Rat.le_trans (baseline_box i T ht).1
      (Rat.mul_le_mul_of_nonneg_right hroot (power_nonneg 350))
  · have hs := (floorSqrt_bounds _ (baselinePrecision T) nn).2.1
    have low : floorSqrt (baselineFactor i * desired i J) (baselinePrecision T) <
        1/power 351 := by
      apply Classical.byContradiction
      intro fail
      have bound := sq_order (radius_nonneg 351)
        (show 1/power 351 ≤ floorSqrt (baselineFactor i * desired i J) (baselinePrecision T)
          by grind only)
      exact Rat.not_le.mpr small (Rat.le_trans bound hs)
    have h := Rat.mul_lt_mul_of_pos_right low (power_pos 350)
    rw [show (1:Rat)/power 351*power 350 = 1/2 by decide +kernel] at h
    exact h

open ConvexUnfolding.SectionH.FixedSupport ConvexUnfolding.SectionH.FixedSupport.Cert

def relief (N J T H : Nat) : Nat → Rat :=
  boxRelief (1/(T:Rat)) (coord 0 J T) (coord 1 J T) (coord 2 J T)
    (reliefEpsilon N T) (reliefParameter H)

theorem in_box (N J T H : Nat) (hj : 1 ≤ J) (le : J ≤ T) :
    InReliefBox ((glob.f0n:Rat)/glob.f0d) ((glob.f1n:Rat)/glob.f1d) ((glob.f2n:Rat)/glob.f2d)
      (relief N J T H) (T:Rat) (coord 0 J T) (coord 1 J T) (coord 2 J T)
      (reliefEpsilon N T) (reliefParameter H) := by
  obtain ⟨g0,g1,g2⟩ := glob_f_eq
  have ht := Nat.le_trans hj le
  obtain ⟨e0,e1⟩ := reliefEpsilon_bounds N T ht
  obtain ⟨x0,x1⟩ := reliefParameter_bounds H
  unfold InReliefBox
  rw [g0,g1,g2]
  exact ⟨by exact_mod_cast ht, (range 0 J T hj le).1, (range 0 J T hj le).2,
    (range 1 J T hj le).1, (range 1 J T hj le).2, (range 2 J T hj le).1,
    (range 2 J T hj le).2, e0,e1,x0,x1,rfl⟩

end Bridge.Baseline
