module

public import ConvexUnfolding.Nets.Canonical.SourceWanted
public import ConvexUnfolding.Nets.PropW.FieldRun

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The actual first source height satisfies the W4 curvature window

The initial dyadic square root is used literally. Its one-sided rounding
loss and the compression loss give the inherited WWindow, uniformly in the
source count, target, and compression schedule. No height is evaluated.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.SourceWindow

open ConvexUnfolding.SectionC ConvexUnfolding.SectionI
open SourceTargets SourceTargetBounds SourcePlacement SourcePlacementInputs
  SourceConstructor SourceMassBounds SourcePrecisionBudget SourceFinitePrecision
  SourceHeightCompiler CircuitBounds DyadicBounds

theorem source_nu_eq : SourcePlacementInputs.nu=ReliefSelection.nu := rfl

/-- The fixed W4 source coefficient is the literal first birth factor. -/
theorem source_factor_eq : PropW.Rows.csC=factor rootY centerY := by decide +kernel

theorem source_factor_pos : 0<PropW.Rows.csC := by
  rw [source_factor_eq]
  exact factor_positive rootY centerY fixed_center_bounds.1 fixed_center_bounds.2

def firstHeight (T L : Nat) (weights : List Nat) : Rat :=
  ((sourceHeights T L weights (initialBits T weights.length L)).getD 0 (0,0)).2

theorem firstHeight_formula (T L : Nat) (weights : List Nat) (r : Target) (rs : List Target)
    (hr : sourceTargets T L weights=r::rs) :
    firstHeight T L weights=SourceRounding.floorSqrt (PropW.Rows.csC*r.wanted)
      (initialBits T weights.length L) := by
  have hy := source_head_y T L weights r rs hr
  unfold firstHeight sourceHeights sourceReliefs
  rw [hr]
  change (r.item.y/rootY)*0+SourceRounding.floorSqrt (factor rootY r.item.y*r.wanted)
    (initialBits T weights.length L)=_
  rw [hy,←source_factor_eq]
  grind

theorem tolerance_le_epsilon (N T L : Nat) (hN : 0<N) (hT : 0<T) :
    tolerance N T L≤SourcePlacementInputs.nu*epsilon T L := by
  have hn : (1:Rat)≤(N:Rat) := by exact_mod_cast hN
  have ht := tolerance_positive N T L hN hT
  have hm := Rat.mul_le_mul_of_nonneg_right hn (Rat.le_of_lt ht)
  have hc := count_tolerance N T L hN
  rw [massBudget_eq] at hc
  grind

theorem epsilon_target_upper (T L : Nat) (hT : 0<T) :
    epsilon T L≤1/(1000000*(T:Rat)) := by
  have ht : (0:Rat)<(T:Rat) := Rat.natCast_pos.mpr hT
  have hd : (0:Rat)<1000000*(T:Rat) := by grind
  have hm := Rat.mul_le_mul_of_nonneg_left (power_one_le L) (Rat.le_of_lt hd)
  have hle : 1000000*(T:Rat)≤1000000*(T:Rat)*(2:Rat)^L := by simpa only [power,Rat.mul_one] using hm
  exact (positive_inverse_bound _ _ hd hle).2

theorem compression_to_window (T L : Nat) (hT : 0<T) :
    4*SourcePlacementInputs.nu*epsilon T L≤(256/1000000)*ReliefSelection.eta T := by
  have hm := Rat.mul_le_mul_of_nonneg_left (epsilon_target_upper T L hT)
    (show 0≤4*SourcePlacementInputs.nu by have := nu_positive; grind)
  have he : 4*SourcePlacementInputs.nu*(1/(1000000*(T:Rat)))=
      (256/1000000)*ReliefSelection.eta T := by
    unfold ReliefSelection.eta
    rw [←source_nu_eq]
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind
  rw [he] at hm
  exact hm

/-- The requested W4 source-height premise is a conclusion of the literal
source constructor on every nonempty balanced input. -/
theorem firstHeight_window (T L : Nat) (weights : List Nat) (hN : 0<weights.length)
    (hT : 0<T) (hs : weights.sum=3*T) :
    0<firstHeight T L weights ∧
      PropW.WWindow T (firstHeight T L weights*firstHeight T L weights/PropW.Rows.csC) := by
  cases hr : sourceTargets T L weights with
  | nil =>
    have hl := sourceTargets_length T L weights
    rw [hr] at hl
    simp only [List.length_nil] at hl
    omega
  | cons r rs =>
    have hy := source_head_y T L weights r rs hr
    have hf := firstHeight_formula T L weights r rs hr
    have hw := source_target_window T L weights hN hT hs r rs hr
    have he := initial_errors T L weights hN hT hs
    change Errors rootY (initialBits T weights.length L) (tolerance weights.length T L)
      (sourceTargets T L weights) at he
    rw [hr] at he
    have herr := he.1
    simp only [actualInitial,hy,←source_factor_eq,←hf] at herr
    have htol := tolerance_le_epsilon weights.length T L hN hT
    have hlo : 3*SourcePlacementInputs.nu-4*SourcePlacementInputs.nu*epsilon T L≤
        firstHeight T L weights*firstHeight T L weights/PropW.Rows.csC := by grind
    have hhi : firstHeight T L weights*firstHeight T L weights/PropW.Rows.csC≤
        3*SourcePlacementInputs.nu := by grind
    have hbudget := compression_to_window T L hT
    have hv := weightedSources_valid_bounds T L weights hN hT hs
    change ValidBounds rootY (sourceTargets T L weights) at hv
    rw [hr] at hv
    have hq : 0≤PropW.Rows.csC*r.wanted :=
      Rat.mul_nonneg (Rat.le_of_lt source_factor_pos) hv.2.1
    have hh := (SourceRounding.floorSqrt_bounds _ (initialBits T weights.length L) hq).1
    rw [←hf] at hh
    have hp : 0<firstHeight T L weights*firstHeight T L weights/PropW.Rows.csC := by
      have heps := epsilon_le_half T L hT
      have hm := Rat.mul_le_mul_of_nonneg_left heps
        (show 0≤4*SourcePlacementInputs.nu by have := nu_positive; grind)
      have := nu_positive
      grind
    have hheight : 0<firstHeight T L weights := by
      by_cases hz : firstHeight T L weights=0
      · rw [hz] at hp
        simp only [Rat.zero_mul,Rat.div_def] at hp
        grind
      · grind
    refine ⟨hheight,?_,?_⟩
    · rw [source_nu_eq] at hlo hbudget
      exact Rat.le_trans (by grind) hlo
    · simpa only [source_nu_eq] using hhi

end ConvexUnfolding.SectionJ.Canonical.SourceWindow

#print axioms ConvexUnfolding.SectionJ.Canonical.SourceWindow.firstHeight_window
