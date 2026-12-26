module

public import ConvexUnfolding.Polyhedron.Source.FullSourceNeighborhood
public import ConvexUnfolding.Polyhedron.Source.SourceFanReferenceSupport

/-! Copyright (c) 2026 Robert D. Barish. Apache-2.0.
Actual source dictionary reads retain both reference payloads and labels.
These rows connect the complete labeled corner scan to its graph gradients. -/

@[expose] public section
namespace ConvexUnfolding.SectionD.SourceReferenceRows
open Lean.Grind
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionC
open ExprSafety LiteralStellarBirth HistoryPlan KeyedInterpreter SourceRows SourceOverlay
  SourceReferenceSplice SourceReferenceGradients SourceSlopeOrder SourceFanGeometry
  SourceRootedFan SourceRootAdapter SourcePlaneLiteral SourcePlaneJets PointwiseEvaluation
  SourceConstructor SourceFinitePrecision SourcePlacement SourcePlacementInputs
  SourceCurvatureCycle CircuitProgram FixedAssociation FixedGuardConstruction LookupAssociation
  SourceFanReferenceSupport
open PairedHistory (Cell)

abbrev Row := Labels × PointwiseStellarAlgebra.Facet

def rows (previous next : Nat) (a : Sample) : List Sample → List Row
  | [] => [((0,1,previous),(Face.base a).facet)]
  | b::bs =>
      ((previous,0,next),(Face.left a b).facet)::
      ((1,previous,next),(Face.right a b).facet)::rows next (next+1) b bs

def Reads (state : State) (rs : List Row) : Prop :=
  ∀ r, r∈rs → (readFacet state r.1).map (fun f => f.value 0)=some r.2

theorem cell_reference_values (r0 r1 p : E3) (previous next : Nat) (a : Sample) (bs : List Sample)
    (h0 : r0.value 0=origin) (h1 : r1.value 0=port) (hp : p.value 0=samplePoint a)
    (ho : YOrder a bs) (hs : SlopeOrder a bs) :
    (cells r0 r1 p previous next (firstGradient a bs) (tailGradients a bs)).map
      (fun c => (c.labels,c.facet.value 0))=rows previous next a bs := by
  induction bs generalizing p previous next a with
  | nil =>
    simp only [firstGradient,tailGradients,cells,rows,List.map_cons,List.map_nil,
      rootedBase,EFacet.value,hp,h0,h1,normal_value,normal_reference,Face.facet]
    rfl
  | cons b bs ih =>
    have hg : (edgeGradient a b).2≠(firstGradient b bs).2 := by have h := hs.1; grind
    let q := sourcePoint (edgeGradient a b).1 (edgeGradient a b).2
      (firstGradient b bs).1 (firstGradient b bs).2
    have hv : q.value 0=samplePoint b :=
      (sourcePoint_reference _ _ _ _ hg).trans (adjacent_referencePoint a b bs ho hg)
    have ht := ih q next (next+1) b hv ho.2 hs.2
    change (cells r0 r1 p previous next (edgeGradient a b) (referenceGradients b bs)).map _=_
    rw [referenceGradients_decomposition]
    simp only [cells,List.map_cons,rows]
    rw [ht]
    simp only [rootedLeft,rootedRight,EFacet.value,hp,hv,h0,h1,
      reflectX_value,normal_value,normal_reference,Face.facet,reflectXValue,q]

theorem macroCells_reference_values (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    (macroCells env T L weights (initialBits T weights.length L)).map
      (fun c => (c.labels,c.facet.value 0))=
      rows 2 285 (rootY,0) (sourceHeights T L weights (initialBits T weights.length L)) := by
  have hv := macro_roots_value env hrun 0
  exact cell_reference_values _ _ _ _ _ _ _ hv.1 hv.2.1 hv.2.2.1
    (actual_heights_order T L weights hN hT _) (actual_slope_order T L weights hN hT hw hs)

/-- Every actual fixed-history result, after the literal source overlay,
reads the exact labeled reference triangles. Normal extensionality and
successful source reads are conclusions of the fixed association. -/
theorem actual_reference_reads (env : List Node)
    (hrun : run [] MacroCircuitData.program=some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief)=some last)
    (hN : 0<weights.length) (hT : 0<T) (hw : ∀ w, w∈weights → 0<w)
    (hs : weights.sum=3*T) :
    Reads (macroOverlay last T L weights (initialBits T weights.length L))
      (rows 2 285 (rootY,0) (sourceHeights T L weights (initialBits T weights.length L))) := by
  obtain ⟨_,computed,_,hcomputed,_,_,_,hf,_,_,_⟩ := fixed_keyed_association env weights.length relief
  have he : computed=last := Option.some.inj (hcomputed.symm.trans hkey)
  subst computed
  have hframe := macroCells_frame env T L weights (initialBits T weights.length L) relief last hkey hf.1
  intro r hr
  rw [←macroCells_reference_values env hrun T L weights hN hT hw hs] at hr
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hr
  subst r
  simp only
  rw [hframe.2 c hc]
  rfl

def facetGradient (f : PointwiseStellarAlgebra.Facet) : Gradient :=
  graphGradient f.p0 f.p1 f.p2

def dictionaryGradient (state : State) (f : Labels) : Gradient :=
  match readFacet state f with
  | none => (0,0)
  | some payload => facetGradient (payload.value 0)

theorem gradient_read (state : State) (rs : List Row) (hr : Reads state rs)
    (r : Row) (hm : r∈rs) : dictionaryGradient state r.1=facetGradient r.2 := by
  have h := hr r hm
  unfold dictionaryGradient
  cases he : readFacet state r.1 with
  | none => simp [he] at h
  | some f =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    change facetGradient (f.value 0)=facetGradient r.2
    rw [h]

theorem rows_tail_reads (state : State) (previous next : Nat) (a b : Sample) (bs : List Sample)
    (hr : Reads state (rows previous next a (b::bs))) : Reads state (rows next (next+1) b bs) := by
  intro r hm
  exact hr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))

end ConvexUnfolding.SectionD.SourceReferenceRows
