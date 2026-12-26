module

public import ConvexUnfolding.Nets.TheoremT.Numeric
public import ConvexUnfolding.Nets.Fibers.HSchedule

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `Γ < μ_*`: TT's Corollary T (ii) threshold lies below AMB's `μ_*`

AMB hypothesis T (the design notes §1.6) uses
`μ_* = min(2^(-J-2), 2^(-863-L)/(N T²), 2^-1837/T²)` as the type-(r) threshold of Definition 7.1;
TT's Corollary T (ii) (`corT_con_body`, `corT_con_body2`) has `Γ = GammaFHT γ N T = 1/(2^γ N T²)`
with `γ = gammaExponent p`. For the schedule inputs (`marginLossBits = 2`, as `Interface`'s
`withDefaults` gives) FIB's `HSchedule.gamma_lines` give `J+2 < γ`, `864+L < γ`, `1838 < γ`.

Proved (only `propext`, `Classical.choice`, `Quot.sound`):
* `one_div_lt`: `0 < x < y → 1/y < 1/x` (core `Rat` lacks it);
* `power_lt`: `a < b → 2^a < 2^b`;
* `gamma_lt_muStar`: `J+2 < g`, `863+L < g`, `1837 < g`, `0 < N`, `0 < T` ⇒
  `GammaFHT g N T < muStar J L N T`;
* `gamma_lt_muStar_sched`: the same for `g = gammaExponent p`, `J = rowGapExponent p.H`,
  `L = compressionBits p.H`, every schedule input with `p.marginLossBits = 2`, every `N, T ≥ 1`.

So the hypothesis `Γ < dr x` of `FwdA.TFwdSpec` holds with `dr x = μ_*` for TT's `Γ`. -/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.FwdN

open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionB.FiniteSchedule

theorem one_div_lt (x y : Rat) (hx : 0 < x) (hxy : x < y) : 1/y < 1/x := by
  have hy : 0 < y := by grind
  have hxi : 0 < x⁻¹ := Rat.inv_pos.mpr hx
  have hyi : 0 < y⁻¹ := Rat.inv_pos.mpr hy
  have e1 : x * x⁻¹ = 1 := Rat.mul_inv_cancel x (by grind)
  have e2 : y * y⁻¹ = 1 := Rat.mul_inv_cancel y (by grind)
  have p := Rat.mul_pos (Rat.mul_pos hxi hyi) (show 0 < y - x by grind)
  have e3 : x⁻¹ * y⁻¹ * (y - x) = x⁻¹ * (y * y⁻¹) - y⁻¹ * (x * x⁻¹) := by
    generalize x⁻¹ = a; generalize y⁻¹ = b; grind
  rw [e1, e2, Rat.mul_one, Rat.mul_one] at e3
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
  grind

theorem power_lt (a b : Nat) (h : a < b) : power a < power b := by
  have h1 := power_mono (a+1) b h
  rw [power_succ] at h1
  have := power_pos a
  grind

/-- AMB's `μ_* = min(2^(-J-2), 2^(-863-L)/(N T²), 2^-1837/T²)`. -/
def muStar (J L N T : Nat) : Rat :=
  min (1/power (J+2)) (min (1/(power (863+L)*((N:Rat)*((T:Rat)*(T:Rat))))) (1/(power 1837*((T:Rat)*(T:Rat)))))

theorem gamma_lt_muStar (g J L N T : Nat) (h1 : J+2 < g) (h2 : 863+L < g) (h3 : 1837 < g) (hN : 0 < N)
    (hT : 0 < T) : GammaFHT g N T < muStar J L N T := by
  have hNp : (1:Rat) ≤ N := by have := Rat.natCast_le_natCast.mpr hN; simpa using this
  have hTp : (1:Rat) ≤ T := by have := Rat.natCast_le_natCast.mpr hT; simpa using this
  have hTT : (1:Rat) ≤ (T:Rat)*(T:Rat) := by
    have := Rat.mul_le_mul_of_nonneg_left hTp (show (0:Rat) ≤ T by grind); grind
  have hNTT : (1:Rat) ≤ (N:Rat)*((T:Rat)*(T:Rat)) := by
    have := Rat.mul_le_mul_of_nonneg_right hNp (show (0:Rat) ≤ (T:Rat)*(T:Rat) by grind); grind
  have pg := power_pos g
  have big : power g ≤ power g * ((N:Rat)*((T:Rat)*(T:Rat))) := by
    have := Rat.mul_le_mul_of_nonneg_left hNTT (Rat.le_of_lt pg); grind
  unfold GammaFHT muStar
  have a1 : 1/(power g*((N:Rat)*((T:Rat)*(T:Rat)))) < 1/power (J+2) :=
    one_div_lt _ _ (power_pos _) (by have := power_lt _ _ h1; grind)
  have a2 : 1/(power g*((N:Rat)*((T:Rat)*(T:Rat)))) < 1/(power (863+L)*((N:Rat)*((T:Rat)*(T:Rat)))) := by
    refine one_div_lt _ _ (Rat.mul_pos (power_pos _) (by grind)) ?_
    have := power_lt _ _ h2
    have hpos : (0:Rat) < (N:Rat)*((T:Rat)*(T:Rat)) := by grind
    have m1 := Rat.mul_lt_mul_of_pos_right this hpos
    exact m1
  have a3 : 1/(power g*((N:Rat)*((T:Rat)*(T:Rat)))) < 1/(power 1837*((T:Rat)*(T:Rat))) := by
    refine one_div_lt _ _ (Rat.mul_pos (power_pos _) (by grind)) ?_
    have := power_lt _ _ h3
    have hpos : (0:Rat) < (T:Rat)*(T:Rat) := by grind
    have m1 := Rat.mul_lt_mul_of_pos_right this hpos
    have m2 : power g*((T:Rat)*(T:Rat)) ≤ power g*((N:Rat)*((T:Rat)*(T:Rat))) := by
      have := Rat.mul_le_mul_of_nonneg_right hNp (Rat.le_of_lt hpos)
      have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt pg)
      grind
    grind
  grind

/-- **`Γ < μ_*` for the schedule**: TT's Corollary T (ii) threshold is below AMB's type-(r)
threshold, for every schedule input with `marginLossBits = 2` and every `N, T ≥ 1`. -/
theorem gamma_lt_muStar_sched (p : Inputs) (hm : p.marginLossBits = 2) (N T : Nat) (hN : 0 < N) (hT : 0 < T) :
    GammaFHT (gammaExponent p) N T < muStar (rowGapExponent p.H) (compressionBits p.H) N T := by
  obtain ⟨h1, h2, h3, _, _⟩ := HSchedule.gamma_lines p hm
  exact gamma_lt_muStar _ _ _ N T h1 (by omega) (by omega) hN hT

end ConvexUnfolding.SectionI.Fib.FwdN
