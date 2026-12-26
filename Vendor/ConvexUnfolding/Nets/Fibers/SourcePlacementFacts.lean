module

public import ConvexUnfolding.Nets.Fibers.SourceLoads

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Source placement inputs of AMB Lemma 4.8 (H2'(b)) for the Lean reference

The Lean source compiler places source `i` at ordinate
`literalSourceY N T L i = O_y + ε(i/N)(0 − O_y)`, `ε = epsilon T L = 1/(10^6 T 2^L)`,
`O_y = centerY = δ(1+δ)/(1+2δ)` (inherited, `SourcePlacement`). Proved, for **every** `L`:

* `centerY_gt`: `δ/2 < O_y`;
* `sourceY_gt`: `δ/2 < y_i` for `i ≤ N` (`N, T ≥ 1`);
* `spacing_eq`: `y_i − y_{i+1} = O_y · z / 10^6` with `z = 1/(2^L N T)`;
* `spacing_gt`: `y_i − y_{i+1} > δ z/(2·10^6)` — the spacing hypothesis of `Scores.lemma48`;
* `lemma48_lean`: `Scores.lemma48` with `y > δ/2` and the spacing discharged from the Lean
  placement, and the curvature hypothesis `κ > ν/(2T)` as the inherited `halfMass` bound:
  `κ_L · y_U · (y_U − y_L) > 2^-863 · (w/ν) · z = 2^(-863-L)/(N T²)` for consecutive sources.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.Place

open ConvexUnfolding.SectionC
open SourcePlacement SourcePlacementInputs SourceCurvatureMargin

theorem centerY_gt : delta/2 < centerY := by unfold centerY delta; decide +kernel

theorem epsilon_def (T L : Nat) : epsilon T L = 1/(1000000*(T:Rat)*(2:Rat)^L) := rfl

theorem epsilon_le (T L : Nat) (hT : 0 < T) : epsilon T L ≤ 1/1000000 := by
  have ht : (1:Rat) ≤ (T:Rat) := by
    have h := Rat.natCast_le_natCast.mpr (show 1 ≤ T by omega)
    simpa only [Rat.natCast_ofNat] using h
  have hp : 1 ≤ (2:Rat)^L := DyadicBounds.power_one_le L
  have hle : (1000000:Rat) ≤ 1000000*(T:Rat)*(2:Rat)^L := by
    have h1 := Rat.mul_le_mul_of_nonneg_left ht (show (0:Rat) ≤ 1000000 by decide)
    have h2 := Rat.mul_le_mul_of_nonneg_left hp (show (0:Rat) ≤ 1000000*(T:Rat) by grind)
    grind
  have hi := (CircuitBounds.positive_inverse_bound _ _ (show (0:Rat) < 1000000 by decide) hle).2
  rw [epsilon_def]; exact hi

theorem epsilon_nonneg (T L : Nat) (hT : 0 < T) : 0 ≤ epsilon T L := by
  have ht : 0 < (T:Rat) := Rat.natCast_pos.mpr hT
  have hp : 0 < (2:Rat)^L := Rat.pow_pos (by decide)
  rw [epsilon_def]
  exact Rat.le_of_lt (Scores.div_pos' (by decide) (Rat.mul_pos (Rat.mul_pos (by decide) ht) hp))

theorem ratio_le_one (i N : Nat) (hN : 0 < N) (hi : i ≤ N) : (i:Rat)/(N:Rat) ≤ 1 := by
  have hn : 0 < (N:Rat) := Rat.natCast_pos.mpr hN
  have hc : (i:Rat) ≤ (N:Rat) := Rat.natCast_le_natCast.mpr hi
  have e : (i:Rat)/(N:Rat) * (N:Rat) = (i:Rat) := by grind
  apply Rat.not_lt.mp
  intro h
  have := Rat.mul_lt_mul_of_pos_right h hn
  grind

theorem ratio_nonneg (i N : Nat) (hN : 0 < N) : 0 ≤ (i:Rat)/(N:Rat) := by
  have hn : 0 < (N:Rat) := Rat.natCast_pos.mpr hN
  have hc : (0:Rat) ≤ (i:Rat) := Rat.natCast_nonneg
  have e : (i:Rat)/(N:Rat) * (N:Rat) = (i:Rat) := by grind
  apply Rat.not_lt.mp
  intro h
  have := Rat.mul_lt_mul_of_pos_right h hn
  grind

theorem centerY_margin : delta/2 < centerY*(1 - 1/1000000) := by
  unfold centerY delta; decide +kernel

theorem sourceY_gt (N T L i : Nat) (hN : 0 < N) (hT : 0 < T) (hi : i ≤ N) :
    delta/2 < literalSourceY N T L i := by
  have hr1 := ratio_le_one i N hN hi
  have hr0 := ratio_nonneg i N hN
  have he1 := epsilon_le T L hT
  have he0 := epsilon_nonneg T L hT
  have ha1 : epsilon T L * ((i:Rat)/(N:Rat)) ≤ 1/1000000 := by
    have := Rat.mul_le_mul_of_nonneg_left hr1 he0
    grind
  have hc0 : 0 < centerY := by unfold centerY delta; decide +kernel
  have hm := Rat.mul_le_mul_of_nonneg_left ha1 (Rat.le_of_lt hc0)
  have hcm := centerY_margin
  unfold literalSourceY
  grind

/-- `z = 1/(2^L N T)`. -/
def zOf (N T L : Nat) : Rat := 1/((2:Rat)^L*(N:Rat)*(T:Rat))

theorem spacing_eq (N T L i : Nat) (hN : 0 < N) (hT : 0 < T) :
    literalSourceY N T L i - literalSourceY N T L (i+1) = centerY * zOf N T L / 1000000 := by
  have hn : (N:Rat) ≠ 0 := by have := Rat.natCast_pos.mpr hN; grind
  have ht : (T:Rat) ≠ 0 := by have := Rat.natCast_pos.mpr hT; grind
  have hp : (2:Rat)^L ≠ 0 := by have : 0 < (2:Rat)^L := Rat.pow_pos (by decide); grind
  unfold literalSourceY zOf epsilon
  push_cast
  grind

theorem zOf_pos (N T L : Nat) (hN : 0 < N) (hT : 0 < T) : 0 < zOf N T L := by
  unfold zOf
  exact Scores.div_pos' (by decide) (Rat.mul_pos (Rat.mul_pos (Rat.pow_pos (by decide))
    (Rat.natCast_pos.mpr hN)) (Rat.natCast_pos.mpr hT))

theorem spacing_gt (N T L i : Nat) (hN : 0 < N) (hT : 0 < T) :
    delta * zOf N T L / 2000000 < literalSourceY N T L i - literalSourceY N T L (i+1) := by
  rw [spacing_eq N T L i hN hT]
  have hz := zOf_pos N T L hN hT
  have := Rat.mul_lt_mul_of_pos_right centerY_gt hz
  grind

/-- **AMB Lemma 4.8's product bound for the Lean placement, every `L`.** For consecutive sources
`U = A_i`, `L = A_{i+1}` (`i + 1 ≤ N`) and any curvature `κ > ν/(2T)` (the inherited
`halfMass` bound of the actual scanned curvatures): `κ · y_U · (y_U − y_L) > 2^-863 (w/ν) z`
with `w = ν/T`, `z = 1/(2^L N T)`, i.e. `> 2^(-863-L)/(N T²)`. -/
theorem lemma48_lean (N T L i : Nat) (hN : 0 < N) (hT : 0 < T) (hi : i + 1 ≤ N) (κ : Rat)
    (hκ : halfMass T < κ) :
    (1/(2:Rat)^863) * ((nu/(T:Rat))/Scores.nu) * zOf N T L <
      κ * literalSourceY N T L i * (literalSourceY N T L i - literalSourceY N T L (i+1)) := by
  have ht : 0 < (T:Rat) := Rat.natCast_pos.mpr hT
  have hw : 0 < nu/(T:Rat) := Scores.div_pos' nu_positive ht
  have hh : halfMass T = (nu/(T:Rat))/2 := by unfold halfMass; grind
  have hy := sourceY_gt N T L i hN hT (by omega)
  have hd := spacing_gt N T L i hN hT
  rw [← Loads.delta_eq] at hy hd
  exact Scores.lemma48 (nu/(T:Rat)) (zOf N T L) κ _ _ hw (zOf_pos N T L hN hT) (hh ▸ hκ) hy hd

end ConvexUnfolding.SectionI.Fib.Place
