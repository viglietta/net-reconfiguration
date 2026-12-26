import ConvexUnfolding.Nets.PropW.BoxCert
import Bridge.Baseline

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.NominalReserve

open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.ReliefSelection

private theorem spent (T : Nat) (hT : 1 ≤ T) (k : Rat) :
    eta T * (k / etaMax) = k * (1 / (T : Rat)) := by
  have ht : (1 : Rat) ≤ (T : Rat) := by exact_mod_cast hT
  have tn : (T : Rat) ≠ 0 := by grind
  have en : etaMax ≠ 0 := by
    have pos : 0 < etaMax := div_pos' _ _ nu_pos (by decide)
    grind
  have scaled : eta T * (T : Rat) = etaMax := by unfold eta etaMax; grind
  grind

private theorem quadratic (T : Nat) (hT : 1 ≤ T) (q : Rat) :
    eta T * (min 0 q * etaMax) ≤ q * (eta T * eta T) := by
  have pos := Rat.le_of_lt (eta_pos T hT)
  have bound := eta_le_max T hT
  have neg : min 0 q ≤ 0 := by grind
  have low : min 0 q ≤ q := by grind
  have left := Rat.mul_le_mul_of_nonneg_left neg pos
  have product := Rat.mul_le_mul_of_nonneg_left bound
    (show 0 ≤ -(eta T * min 0 q) by grind)
  have right := Rat.mul_le_mul_of_nonneg_right low (Rat.mul_nonneg pos pos)
  grind

def Shifted (T i : Nat) (t Δ : Rat) : Prop :=
  let z := (baselineLambda i * (t / power 350 * (t / power 350) / baselineFactor i) - Δ)
    - nu * (baselineLoad i : Rat)
  eta T - eta T / power 60 ≤ z ∧ z ≤ eta T

theorem unshifted {T i : Nat} {t : Rat} (win : BaselineOK T i t) : Shifted T i t 0 := by
  unfold Shifted
  have zero (x : Rat) : x - 0 = x := by grind
  simpa only [zero] using window_bounds T i t win

theorem shifted_precise (R : RowPoly) (T : Nat) (t0 t1 t2 Wv Δ : Rat)
    (hT : 1 ≤ T) (w0 : Shifted T 0 t0 Δ) (w1 : Shifted T 1 t1 Δ)
    (w2 : Shifted T 2 t2 Δ) (hW : WWindow T Wv) :
    eta T * R.mLo + R.K * (1 - 1/(T : Rat)) + Δ * (R.b0+R.b1+R.b2) ≤
      R.eval t0 t1 t2 (1/(T : Rat)) Wv := by
  have nonneg := Rat.le_of_lt (eta_pos T hT)
  have left (i : Nat) (t b : Rat) (window : Shifted T i t Δ) :
      eta T * loB b ≤ b * (baselineLambda i * (t/power 350 * (t/power 350) /
        baselineFactor i) - Δ - nu*(baselineLoad i : Rat)) :=
    loB_le b _ _ nonneg window.1 window.2
  have l0 := left 0 t0 R.b0 w0
  have l1 := left 1 t1 R.b1 w1
  have l2 := left 2 t2 R.b2 w2
  have lw := kw_lo R.kw Wv _ nonneg hW.1 hW.2
  have lq := quadratic T hT R.Cq
  rw [show ((baselineLoad 0 : Nat) : Rat) = 1 by unfold baselineLoad; grind] at l0
  rw [show ((baselineLoad 1 : Nat) : Rat) = 2 by unfold baselineLoad; grind] at l1
  rw [show ((baselineLoad 2 : Nat) : Rat) = 0 by unfold baselineLoad; grind] at l2
  rw [row_split R T hT t0 t1 t2 Wv]
  unfold RowPoly.mLo
  rw [Rat.mul_add, Rat.mul_add, spent T hT]
  unfold RowPoly.bLo
  clear left w0 w1 w2 hW
  generalize baselineLambda 0*(t0/power 350*(t0/power 350)/baselineFactor 0) = a at l0 ⊢
  generalize baselineLambda 1*(t1/power 350*(t1/power 350)/baselineFactor 1) = b at l1 ⊢
  generalize baselineLambda 2*(t2/power 350*(t2/power 350)/baselineFactor 2) = c at l2 ⊢
  grind

theorem shifted_nominal (R : RowPoly) (T : Nat) (t0 t1 t2 Wv Δ : Rat)
    (hT : 1 ≤ T) (w0 : Shifted T 0 t0 Δ) (w1 : Shifted T 1 t1 Δ)
    (w2 : Shifted T 2 t2 Δ) (hW : WWindow T Wv)
    (hm : 1 / power 1391 ≤ R.mLo) :
    radius 1997 / (T : Rat) + R.K * (1 - 1/(T : Rat)) + Δ * (R.b0+R.b1+R.b2) ≤
      R.eval t0 t1 t2 (1/(T : Rat)) Wv := by
  have eq : eta T * (1 / power 1391) = radius 1997 / (T : Rat) := by
    have factors : power 1997 = power 600 * power 6 * power 1391 := by
      rw [← power_add, ← power_add]
    have six : power 6 = 64 := by decide
    unfold eta nu radius
    rw [factors, six]
    have := power_ne_zero 600
    have := power_ne_zero 1391
    grind
  have margin := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt (eta_pos T hT))
  rw [eq] at margin
  have lower := shifted_precise R T t0 t1 t2 Wv Δ hT w0 w1 w2 hW
  grind

theorem shifted_reserve (R : RowPoly) (T : Nat) (t0 t1 t2 Wv Δ : Rat)
    (hT : 1 ≤ T) (w0 : Shifted T 0 t0 Δ) (w1 : Shifted T 1 t1 Δ)
    (w2 : Shifted T 2 t2 Δ) (hW : WWindow T Wv)
    (_hK : 0 ≤ R.K) (hm : 1 / power 1391 ≤ R.mLo) :
    radius 1997 / ((T : Rat)*T) + R.K * (1 - 1/(T : Rat)) + Δ * (R.b0+R.b1+R.b2) ≤
      R.eval t0 t1 t2 (1/(T : Rat)) Wv := by
  have ht : (1 : Rat) ≤ (T : Rat) := by exact_mod_cast hT
  have pos : 0 < (T : Rat) := by grind
  have sq := Rat.mul_pos pos pos
  have posMargin := div_pos' _ _ (radius_pos 1997) sq
  have pay := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_of_lt posMargin)
  have unit : radius 1997 / ((T:Rat)*T) * T = radius 1997 / (T:Rat) := by
    have tn : (T : Rat) ≠ 0 := by grind
    grind
  rw [unit, Rat.mul_one] at pay
  have lower := shifted_nominal R T t0 t1 t2 Wv Δ hT w0 w1 w2 hW hm
  grind

theorem nominal (R : RowPoly) (T : Nat) (t0 t1 t2 Wv : Rat)
    (hT : 1 ≤ T) (w0 : BaselineOK T 0 t0) (w1 : BaselineOK T 1 t1)
    (w2 : BaselineOK T 2 t2) (hW : WWindow T Wv)
    (hm : 1 / power 1391 ≤ R.mLo) :
    radius 1997 / (T : Rat) + R.K * (1 - 1/(T : Rat)) ≤
      R.eval t0 t1 t2 (1/(T : Rat)) Wv := by
  simpa only [Rat.zero_mul, Rat.add_zero] using shifted_nominal R T t0 t1 t2 Wv 0
    hT (unshifted w0) (unshifted w1) (unshifted w2) hW hm

theorem reserve (R : RowPoly) (T : Nat) (t0 t1 t2 Wv : Rat)
    (hT : 1 ≤ T) (w0 : BaselineOK T 0 t0) (w1 : BaselineOK T 1 t1)
    (w2 : BaselineOK T 2 t2) (hW : WWindow T Wv)
    (hK : 0 ≤ R.K) (hm : 1 / power 1391 ≤ R.mLo) :
    radius 1997 / ((T : Rat)*T) + R.K * (1 - 1/(T : Rat)) ≤
      R.eval t0 t1 t2 (1/(T : Rat)) Wv := by
  simpa only [Rat.zero_mul, Rat.add_zero] using shifted_reserve R T t0 t1 t2 Wv 0
    hT (unshifted w0) (unshifted w1) (unshifted w2) hW hK hm

theorem actual (R : RowPoly) {h J T : Nat} (hj : 1 ≤ J) (split : T = (64*h+1)*J)
    {Wv : Rat} (hW : WWindow T Wv) (hK : 0 ≤ R.K) (hm : 1 / power 1391 ≤ R.mLo) :
    radius 1997 / ((T : Rat)*T) + R.K * (1 - 1/(T : Rat)) +
        (h:Rat) * (nu / (T:Rat)) * (R.b0+R.b1+R.b2) ≤
      R.eval (Baseline.coord 0 J T) (Baseline.coord 1 J T) (Baseline.coord 2 J T)
        (1/(T : Rat)) Wv := by
  have ht : 1 ≤ T := by rw [split]; exact Nat.mul_pos (by omega) hj
  exact shifted_reserve R T _ _ _ Wv _ ht
    (Baseline.shifted_window 0 hj split) (Baseline.shifted_window 1 hj split)
    (Baseline.shifted_window 2 hj split) hW hK hm

end Bridge.NominalReserve
