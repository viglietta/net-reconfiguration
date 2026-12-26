module

public import ConvexUnfolding.Polyhedron.Source.SourceReferenceRows

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
The complete labeled mesh's actual directed-neighbor curvature scan reads
the overlaid dictionary and returns the compiler's curvature list exactly. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.ActualSourceCurvatures
open Lean.Grind
open ConvexUnfolding.SectionC
open HistoryPlan KeyedInterpreter SourceReferenceGradients SourceFanGeometry
  SourceCurvatureCycle SourceConstructor SourceFinitePrecision SourcePlacement SourcePlacementInputs
  SourceRootedFan SourceOverlay SourceReferenceSplice CircuitProgram FixedGuardConstruction FixedAssociation LookupAssociation
  SourceIncidence DirectedSourceCorners UniqueDirectedNeighbors FullSourceNeighborhood SourceReferenceRows
  SourceFanReferenceSupport SourceMassBounds SourceMomentBounds SourceCurvatureMargin

def curvatureList (state : State) (fs : List Labels) (next : Nat) : Nat → Option (List Rat)
  | 0 => some []
  | n+1 => do
      let k ← curvature fs next (dictionaryGradient state)
      let ks ← curvatureList state fs (next+1) n
      return k::ks

def lastWriteCurvatureList (state : State) (fs : List Labels) (next : Nat) : Nat → Option (List Rat)
  | 0 => some []
  | n+1 => do
      let k ← lastWriteCurvature fs next (dictionaryGradient state)
      let ks ← lastWriteCurvatureList state fs (next+1) n
      return k::ks

theorem lastWriteCurvatureList_eq (state : State) (n next remaining : Nat)
    (hlo : 285≤next) (hhi : next+remaining≤285+n) :
    lastWriteCurvatureList state (fullLabels n) next remaining=
      curvatureList state (fullLabels n) next remaining := by
  induction remaining generalizing next with
  | zero => rfl
  | succ remaining ih =>
    have hv : 285+(next-285)=next := by omega
    have hc := full_source_lastWrite n (next-285) (by omega) (dictionaryGradient state)
    rw [hv] at hc
    have ht := ih (next+1) (by omega) (by omega)
    simp only [lastWriteCurvatureList,curvatureList,hc,ht]

def weightedMoment (center : Rat) : List Sample → List Rat → Rat
  | b::bs,k::ks => k*(b.1-center).abs+weightedMoment center bs ks
  | _,_ => 0

theorem weightedMoment_cycles (center : Rat) (a : Sample) (bs : List Sample) :
    weightedMoment center bs (sourceCycles a bs)=cycleMoment center a bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [sourceCycles,weightedMoment,cycleMoment,ih]

theorem head_curvature (state : State) (fs : List Labels) (previous next : Nat)
    (a b : Sample) (bs : List Sample) (hp : 2≤previous) (hn : previous<next)
    (hi : incident fs next=currentStar previous next bs.length)
    (hr : Reads state (rows previous next a (b::bs))) :
    curvature fs next (dictionaryGradient state)=some (curvatureCycle a b bs) := by
  have hl := gradient_read state _ hr
    ((previous,0,next),(Face.left a b).facet) (by simp [rows])
  have hrgt := gradient_read state _ hr
    ((1,previous,next),(Face.right a b).facet) (by simp [rows])
  have ht := rows_tail_reads state previous next a b bs hr
  cases bs with
  | nil =>
    have hb := gradient_read state _ ht ((0,1,next),(Face.base b).facet) (by simp [rows])
    have h := terminal_curvature fs previous next hp hn (by simpa [currentStar] using hi)
      (dictionaryGradient state)
    simpa only [hl,hrgt,hb,facetGradient,Face.facet,curvatureCycle,terminalCycle] using h
  | cons c cs =>
    have hal := gradient_read state _ ht
      ((next,0,next+1),(Face.left b c).facet) (by simp [rows])
    have har := gradient_read state _ ht
      ((1,next,next+1),(Face.right b c).facet) (by simp [rows])
    have h := interior_curvature fs previous next hp hn (by simpa [currentStar] using hi)
      (dictionaryGradient state)
    simpa only [hl,hrgt,hal,har,facetGradient,Face.facet,curvatureCycle,interiorCycle] using h

theorem curvatureList_cycles (state : State) (fs : List Labels) (previous next : Nat)
    (a : Sample) (bs : List Sample) (hp : 2≤previous) (hn : previous<next)
    (hi : ∀ s, s∈stars previous next bs.length → incident fs s.1=s.2)
    (hr : Reads state (rows previous next a bs)) :
    curvatureList state fs next bs.length=some (sourceCycles a bs) := by
  induction bs generalizing previous next a with
  | nil => rfl
  | cons b bs ih =>
    have hhead : incident fs next=currentStar previous next bs.length :=
      hi (next,currentStar previous next bs.length) (List.mem_cons_self)
    have hk := head_curvature state fs previous next a b bs hp hn hhead hr
    have htail := ih next (next+1) b (by omega) (by omega)
      (fun s hs => hi s (List.mem_cons_of_mem _ hs))
      (rows_tail_reads state previous next a b bs hr)
    simp only [List.length_cons,curvatureList,hk,htail,Option.bind,Bind.bind,pure,Pure.pure,sourceCycles]

/-- No neighborhood, normal-row, or curvature correctness field is
assumed: the full actual label list and literal dictionary overlay are run. -/
theorem actual_source_curvatures (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    curvatureList (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length=
      some (SourceMassBounds.compiledCurvatures rootY (initialBits T weights.length L)
        (sourceTargets T L weights)) := by
  have hreads := actual_reference_reads env hrun T L weights relief last hkey hN hT hw hs
  have hi : ∀ s, s∈stars 2 285
      (sourceHeights T L weights (initialBits T weights.length L)).length →
      incident (fullLabels weights.length) s.1=s.2 := by
    rw [sourceHeights_length]
    exact full_stars_incident weights.length
  have h := curvatureList_cycles _ _ 2 285 (rootY,0)
    (sourceHeights T L weights (initialBits T weights.length L)) (by decide) (by decide) hi hreads
  rw [sourceHeights_length,actual_source_cycles T L weights hN hT] at h
  exact h

theorem actual_source_curvatures_cycles (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    curvatureList (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length=
      some (sourceCycles (rootY,0) (sourceHeights T L weights (initialBits T weights.length L))) := by
  rw [actual_source_curvatures env hrun T L weights relief last hkey hN hT hw hs,
    actual_source_cycles T L weights hN hT]

/-- The same exact result with the last-write oriented-edge dictionary rule
of the inherited implementation, preserving the original incident scan order. -/
theorem actual_source_lastWrite_curvatures (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    lastWriteCurvatureList (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length=
      some (SourceMassBounds.compiledCurvatures rootY (initialBits T weights.length L)
        (sourceTargets T L weights)) := by
  rw [lastWriteCurvatureList_eq _ weights.length 285 weights.length (by omega) (by omega)]
  exact actual_source_curvatures env hrun T L weights relief last hkey hN hT hw hs

/-- The positive curvature margin now applies to the values returned by
the complete labeled scan, including the terminal three-face source. -/
theorem actual_scanned_curvature_margin (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (ks : List Rat)
    (hk : curvatureList (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length=some ks) :
    (∀ k, k∈ks → halfMass T<k) ∧ ks.sum<4*nu := by
  have he := actual_source_curvatures_cycles env hrun T L weights relief last hkey hN hT hw hs
  have hks := Option.some.inj (hk.symm.trans he)
  rw [hks]
  exact ⟨actual_source_cycles_lower T L weights hN hT hw hs,
    actual_source_cycles_mass T L weights hN hT hs⟩

theorem actual_scanned_curvature_moment (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀w, w∈weights → 0<w)
    (hs : weights.sum=3*T) (ks : List Rat)
    (hk : curvatureList (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length=some ks) :
    0≤weightedMoment centerY (sourceHeights T L weights (initialBits T weights.length L)) ks ∧
      weightedMoment centerY (sourceHeights T L weights (initialBits T weights.length L)) ks<
        momentBudget T L := by
  have he := actual_source_curvatures_cycles env hrun T L weights relief last hkey hN hT hw hs
  have hks := Option.some.inj (hk.symm.trans he)
  rw [hks,weightedMoment_cycles]
  exact actual_source_cycles_moment T L weights hN hT hw hs

end ConvexUnfolding.SectionD.ActualSourceCurvatures
