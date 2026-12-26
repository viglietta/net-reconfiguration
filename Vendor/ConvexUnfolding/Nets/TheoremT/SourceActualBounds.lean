module

public import ConvexUnfolding.Nets.TheoremT.SourceActualLists

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual source aggregates satisfy the scheduled mass and moment bounds

The curvature and sample lists are those of one fixed reference output. The
moment bound retains the compression factor and is centered at the literal
macro circumcenter. Only the stated combinatorial owner load is used.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionB.FiniteSchedule
open SourceOverlay SourceReferenceSplice SourceFinitePrecision SourcePlacement SourceMassBounds
  SourcePlacementInputs CircuitBounds

theorem reference_scanned_mass (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (sel : List Bool) (a : Nat)
    (ha : SATWeights.choose o.compiled.weights sel=a*srcT x) :
    Bounded (Loads.selSum sel (referenceCurvatures H x o)-(a:Rat)*nu)
      (massBudget (srcT x) (compressionBits (H x))) := by
  obtain ⟨hrun,hkey,hN,hT,hn,ht,hw,hs⟩ := reference_source_data H x src hx o href
  have hscan : ActualSourceCurvatures.curvatureList
      (macroOverlay o.fixedState o.compiled.target (compressionBits (H x)) o.compiled.weights
        (initialBits o.compiled.target o.compiled.weights.length (compressionBits (H x))))
      (fullLabels o.compiled.weights.length) 285 o.compiled.weights.length=
      some (referenceCurvatures H x o) := by
    simpa only [Con.pointStore,hN] using reference_curvature_scan H x src hx o href
  have h := scanned_balanced_mass o.environment hrun o.compiled.target (compressionBits (H x))
    o.compiled.weights _ o.fixedState hkey hn ht hw hs (referenceCurvatures H x o) hscan sel a
    (by rw [hT]; exact ha)
  simpa only [hT] using h

theorem reference_scanned_moment (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (sel : List Bool) :
    Bounded (Loads.selMoment circumC.2 sel (SPos.srcHts H x o) (referenceCurvatures H x o))
      (massBudget (srcT x) (compressionBits (H x))/4) := by
  obtain ⟨hrun,hkey,hN,hT,hn,ht,hw,hs⟩ := reference_source_data H x src hx o href
  have hscan : ActualSourceCurvatures.curvatureList
      (macroOverlay o.fixedState o.compiled.target (compressionBits (H x)) o.compiled.weights
        (initialBits o.compiled.target o.compiled.weights.length (compressionBits (H x))))
      (fullLabels o.compiled.weights.length) 285 o.compiled.weights.length=
      some (referenceCurvatures H x o) := by
    simpa only [Con.pointStore,hN] using reference_curvature_scan H x src hx o href
  have h := scanned_moment_bound o.environment hrun o.compiled.target (compressionBits (H x))
    o.compiled.weights _ o.fixedState hkey hn ht hw hs (referenceCurvatures H x o) hscan sel
  have hc : circumC.2=centerY := rfl
  simpa only [SPos.srcHts,hT,hc] using h

theorem reference_budget_nonneg (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) : 0≤massBudget (srcT x) (compressionBits (H x))/4 := by
  obtain ⟨_,_,_,hT,_,ht,_⟩ := reference_source_data H x src hx o href
  have ht' : 0<srcT x := by omega
  have hb := (massBudget_bounds (srcT x) (compressionBits (H x)) ht').1
  grind

theorem reference_selected_mass (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (V : Nat → Fin 3 → Point Rat)
    (hs : FieldStrain (2*srcN x+1) (face (srcN x) (refP o))
      (fun F k => refH o (label (srcN x) F k)) 0 V) (own : List Nat) (c a : Nat)
    (ha : SATWeights.choose o.compiled.weights (ownerMask (srcN x) own c)=a*srcT x) :
    Bounded (mass (selected (srcN x) own c) (curv (srcN x) (refP o) (sourceU (srcN x) V))-
      (a:Rat)*nu) (massBudget (srcT x) (compressionBits (H x))) := by
  rw [selected_mass_list,reference_curvature_list H x src hx o href V hs]
  exact reference_scanned_mass H x src hx o href _ a ha

theorem reference_total_mass (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (V : Nat → Fin 3 → Point Rat)
    (hs : FieldStrain (2*srcN x+1) (face (srcN x) (refP o))
      (fun F k => refH o (label (srcN x) F k)) 0 V) :
    Bounded (mass (sources (srcN x)) (curv (srcN x) (refP o) (sourceU (srcN x) V))-3*nu)
      (massBudget (srcT x) (compressionBits (H x))) := by
  obtain ⟨_,_,hN,hT,_,_,_,hsum⟩ := reference_source_data H x src hx o href
  rw [total_mass_list,reference_curvature_list H x src hx o href V hs]
  apply reference_scanned_mass H x src hx o href _ 3
  rw [List.map_const',show (sources (srcN x)).length=o.compiled.weights.length by
    simp only [sources,List.length_map,List.length_range,hN],choose_all_true,hsum,hT]

theorem reference_selected_moment (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (V : Nat → Fin 3 → Point Rat)
    (hs : FieldStrain (2*srcN x+1) (face (srcN x) (refP o))
      (fun F k => refH o (label (srcN x) F k)) 0 V) (own : List Nat) (c : Nat) :
    Box (sub2 (moment (selected (srcN x) own c) (refP o)
        (curv (srcN x) (refP o) (sourceU (srcN x) V)))
      (scale2 (mass (selected (srcN x) own c) (curv (srcN x) (refP o) (sourceU (srcN x) V))) circumC))
      (massBudget (srcT x) (compressionBits (H x))/4) := by
  have hx' : ∀ z, Capped.src (srcN x) z → (refP o z).1=circumC.1 := by
    intro z hz
    rw [reference_source_sample H x src hx o href z hz]
    rfl
  have hy : ∀ z, Capped.src (srcN x) z → (referenceSample H x o z).1=(refP o z).2 := by
    intro z hz
    rw [reference_source_sample H x src hx o href z hz]
  rw [selected_centered_moment (srcN x) own c (refP o) (referenceSample H x o) _ circumC hx' hy,
    reference_sample_list H x src hx o href,reference_curvature_list H x src hx o href V hs]
  exact ⟨bounded_zero _ (reference_budget_nonneg H x src hx o href),
    reference_scanned_moment H x src hx o href _⟩

theorem reference_total_moment (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (V : Nat → Fin 3 → Point Rat)
    (hs : FieldStrain (2*srcN x+1) (face (srcN x) (refP o))
      (fun F k => refH o (label (srcN x) F k)) 0 V) :
    Box (sub2 (moment (sources (srcN x)) (refP o)
        (curv (srcN x) (refP o) (sourceU (srcN x) V)))
      (scale2 (mass (sources (srcN x)) (curv (srcN x) (refP o) (sourceU (srcN x) V))) circumC))
      (massBudget (srcT x) (compressionBits (H x))/4) := by
  have hx' : ∀ z, Capped.src (srcN x) z → (refP o z).1=circumC.1 := by
    intro z hz
    rw [reference_source_sample H x src hx o href z hz]
    rfl
  have hy : ∀ z, Capped.src (srcN x) z → (referenceSample H x o z).1=(refP o z).2 := by
    intro z hz
    rw [reference_source_sample H x src hx o href z hz]
  rw [total_centered_moment (srcN x) (refP o) (referenceSample H x o) _ circumC hx' hy,
    reference_sample_list H x src hx o href,reference_curvature_list H x src hx o href V hs]
  exact ⟨bounded_zero _ (reference_budget_nonneg H x src hx o href),
    reference_scanned_moment H x src hx o href _⟩

#print axioms reference_selected_mass
#print axioms reference_total_mass
#print axioms reference_selected_moment
#print axioms reference_total_moment
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped
