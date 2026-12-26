module

public import ConvexUnfolding.Nets.TheoremT.SourceRowBounds
public import ConvexUnfolding.Nets.Fibers.FwdNum

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Source errors retain the scheduled compression factor

The scanned-mesh moment estimate is used before the inherited coarser bound
drops its factor `2^-L`. The row reserve therefore follows at the unchanged
compression schedule, independently of the number of sources.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind ConvexUnfolding.SectionC ConvexUnfolding.SectionI
  ConvexUnfolding.SectionD ConvexUnfolding.SectionB.FiniteSchedule
open CircuitBounds DyadicBounds SourcePlacement SourcePlacementInputs SourceMassBounds
  SourceMomentBounds SourceTargets SourceConstructor SourcePrecisionBudget
  HistoryPlan KeyedInterpreter SourceReferenceGradients SourceFanGeometry SourceCurvatureCycle
  SourceFinitePrecision CircuitProgram FixedAssociation SourceCurvatureMargin
open ConvexUnfolding.SectionD.SourceOverlay ConvexUnfolding.SectionD.SourceReferenceSplice

theorem budget_factor (T L : Nat) : massBudget T L=massBudget T 0*radius L := by
  simp only [massBudget,radius,power,Rat.pow_zero,Rat.mul_one,Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
  grind

theorem budget_le_radius (T L : Nat) (hT : 0<T) : massBudget T L≤radius L := by
  have h0 := (massBudget_bounds T 0 hT).2
  have hn : SourcePlacementInputs.nu≤1 := radius_le_one 600
  have h := Rat.mul_le_mul_of_nonneg_right (show massBudget T 0≤1 by grind) (radius_nonneg L)
  rw [budget_factor]
  simpa only [Rat.one_mul] using h

/-- The complete numerical reserve needed after the `8192E` row estimate. -/
theorem source_row_reserve (T H : Nat) (hT : 0<T) :
    8192*massBudget T (compressionBits H)<radius (rowGapExponent H)/4 := by
  have hb := Rat.mul_le_mul_of_nonneg_left (budget_le_radius T (compressionBits H) hT)
    (show (0:Rat)≤8192 by decide)
  have he : radius (compressionBits H)=radius (rowGapExponent H)*radius 64 := by
    exact SourcePrecisionBudget.radius_add _ _
  have hc : (8192:Rat)*radius 64<1/4 := by decide +kernel
  have hm := Rat.mul_lt_mul_of_pos_left hc (radius_pos (rowGapExponent H))
  rw [he] at hb
  grind

theorem moment_budget_factor (T L : Nat) : momentBudget T L=4*delta*massBudget T L := by
  unfold momentBudget massBudget
  simp only [Rat.div_def]
  grind

theorem moment_budget_quarter (T L : Nat) (hT : 0<T) :
    momentBudget T L≤massBudget T L/4 := by
  have hd : delta≤1/16 := by
    have h := radius_mono 4 120 (by decide)
    have he : radius 4=(1:Rat)/16 := by decide +kernel
    rw [he] at h
    exact h
  have hm := Rat.mul_le_mul_of_nonneg_right (show 4*delta≤(1:Rat)/4 by grind)
    (Rat.le_of_lt (massBudget_bounds T L hT).1)
  rw [moment_budget_factor]
  grind

/-- Both signs of every selected ordinate moment use the same full weighted
moment; no bound on the selector length or source count is required. -/
theorem selected_moment_bound (c : Rat) (sel : List Bool) (ps : List Sample) (ks : List Rat)
    (hk : ∀ k, k∈ks → 0≤k) :
    Bounded (Fib.Loads.selMoment c sel ps ks) (ActualSourceCurvatures.weightedMoment c ps ks) := by
  have h1 := Fib.Loads.selMoment_le c 1 (by decide) (by decide) sel ps ks hk
  have h2 := Fib.Loads.selMoment_le c (-1) (by decide) (by decide) sel ps ks hk
  unfold Bounded
  grind

/-- The retained compression-dependent moment bound for the actual scanned
curvatures of the source constructor. -/
theorem scanned_moment_bound (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (ks : List Rat)
    (hk : ActualSourceCurvatures.curvatureList
      (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length=some ks)
    (sel : List Bool) :
    Bounded (Fib.Loads.selMoment centerY sel (sourceHeights T L weights (initialBits T weights.length L)) ks)
      (massBudget T L/4) := by
  obtain ⟨hpos,_⟩ := ActualSourceCurvatures.actual_scanned_curvature_margin env hrun T L weights relief
    last hkey hN hT hw hs ks hk
  have hhalf : 0<halfMass T := by
    unfold halfMass
    exact Fib.Scores.div_pos' nu_positive (by have := Rat.natCast_pos.mpr hT; grind)
  have hk0 : ∀ k, k∈ks → 0≤k := fun k hkm => Rat.le_of_lt (by have := hpos k hkm; grind)
  have hb := selected_moment_bound centerY sel (sourceHeights T L weights (initialBits T weights.length L)) ks hk0
  obtain ⟨_,hlt⟩ := ActualSourceCurvatures.actual_scanned_curvature_moment env hrun T L weights relief
    last hkey hN hT hw hs ks hk
  exact bounded_mono _ _ _ hb (Rat.le_trans (Rat.le_of_lt hlt) (moment_budget_quarter T L hT))

/-- An owner class with load exactly `a*T` has the corresponding mass error. -/
theorem scanned_balanced_mass (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (ks : List Rat)
    (hk : ActualSourceCurvatures.curvatureList
      (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length=some ks)
    (sel : List Bool) (a : Nat) (ha : SATWeights.choose weights sel=a*T) :
    Bounded (Fib.Loads.selSum sel ks-(a:Rat)*SourcePlacementInputs.nu) (massBudget T L) := by
  have h := Fib.Loads.owner_load_mass_scanned env hrun T L weights relief last hkey hN hT hw hs ks hk sel
  rw [ha,Rat.natCast_mul] at h
  have ht : (T:Rat)≠0 := by have := Rat.natCast_pos.mpr hT; grind
  have he : SourcePlacementInputs.nu*((a:Rat)*(T:Rat)/(T:Rat))=(a:Rat)*SourcePlacementInputs.nu := by grind
  rw [he] at h
  exact ⟨Rat.le_of_lt h.1,Rat.le_of_lt h.2⟩

/-- A nominal row with the scheduled gap keeps at least three quarters of that
gap after the source comparison. The sign may be either positive or negative. -/
theorem row_gap_transport (T H : Nat) (hT : 0<T) (actual nominal : Rat)
    (he : Bounded (actual-nominal) (608*massBudget T (compressionBits H))) :
    (radius (rowGapExponent H)≤nominal → 3*radius (rowGapExponent H)/4<actual) ∧
    (nominal≤-radius (rowGapExponent H) → actual < -(3*radius (rowGapExponent H)/4)) := by
  have hp := (massBudget_bounds T (compressionBits H) hT).1
  have hr := source_row_reserve T H hT
  unfold Bounded at he
  constructor <;> intro hn <;> grind

#print axioms source_row_reserve
#print axioms scanned_moment_bound
#print axioms scanned_balanced_mass
#print axioms row_gap_transport
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
