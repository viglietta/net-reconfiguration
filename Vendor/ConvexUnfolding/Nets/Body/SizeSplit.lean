module

public import ConvexUnfolding.Nets.Body.SizeBounds
public import ConvexUnfolding.Nets.Body.FixedBridge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The split of `size_bounds` (quadratic) between CON and SB, and its assembly

Module `ConvexUnfolding.Nets.Body.SizeSplit`, namespace `ConvexUnfolding.SectionI.Con`.
See the design notes.

* `FixedPartBound D E` (to be proved by CON): every reference-order fixed facet of the actual
  construction, for every valid word and every `0 ≤ xi ≤ 1`, satisfies `FacetBound D E` with
  input-independent `D`, `E`.
* `SourcePartBound cD dD cE dE` (to be proved by SB): every facet of the actual source fan of
  `reference H x` satisfies `FacetBound` with quadratic bounds in `|x| + H x`.
* `RefBitsBound cC dC` (to be proved by SB): every reference coordinate of every vertex of
  `reference H x` has at most `cC·(|x|+H x)^2 + dC` bits.
* **`size_bounds_quad_of_split`** (proved here): the three give `SizeBoundsQuadStatement`.

None of the three hypotheses is proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.ReferenceEmission
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionD.SourceReferenceSplice (splice splice_mem)
open ConvexUnfolding.SectionC.SourceRootedFan (macroSourceFan)
open ConvexUnfolding.SectionB.FiniteSchedule (reliefExponent compressionBits)
open ConvexUnfolding.SectionC.DyadicBounds (power)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-- CON's obligation: input-independent bounds for every reference-order fixed facet. -/
def FixedPartBound (D E : Nat) : Prop :=
  ∀ x src, BinarySource.parse x=some src → ∀ xi : Rat, 0≤xi → xi≤1 →
    ∀ (env : List CircuitProgram.Node) (cs : List Cell) (hlen : cs.length=1798),
      CircuitProgram.run [] MacroCircuitData.program=some env →
      CyclicHistory.history (MacroCircuitLift.facets env)
        (fixedActions (relief (srcN x) (srcT x) xi))=some (cs.map Cell.facet) →
      ∀ g, g∈(referenceCells cs hlen).map Cell.facet → FacetBound D E g

/-- SB's obligation (SB1, source part): quadratic bounds for every facet of the actual source fan. -/
def SourcePartBound (cD dD cE dE : Nat) : Prop :=
  ∀ x src (H : W → Nat), BinarySource.parse x=some src → ∀ o, reference H x=some o →
    ∀ g, g∈macroSourceFan o.environment o.compiled.target (compressionBits (H x)) o.compiled.weights
        (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length (compressionBits (H x))) →
      FacetBound (cD*(x.length+H x)^2+dD) (cE*(x.length+H x)^2+dE) g

/-- SB's obligation (SB2): quadratic bit bounds for every reference coordinate. -/
def RefBitsBound (cC dC : Nat) : Prop :=
  ∀ x src (H : W → Nat), BinarySource.parse x=some src → ∀ o, reference H x=some o →
    ∀ v, v<vertexCount o → ratBits (refPoint o v).x≤cC*(x.length+H x)^2+dC ∧
      ratBits (refPoint o v).y≤cC*(x.length+H x)^2+dC ∧ ratBits (refPoint o v).z≤cC*(x.length+H x)^2+dC

theorem facetBound_mono (D E D' E' : Nat) (f : EFacet) (h : FacetBound D E f) (hD : D≤D') (hE : E≤E') :
    FacetBound D' E' f := by
  refine ⟨fun c hc => ?_,fun e he => ?_,fun s hs => ?_⟩
  · obtain ⟨a,ha,h1,h2⟩ := h.1 c hc; exact ⟨a,ha,by omega,by omega⟩
  · obtain ⟨a,ha,h1⟩ := h.2.1 e he; exact ⟨a,ha,by omega⟩
  · obtain ⟨a,ha,h1⟩ := h.2.2 s hs; exact ⟨a,ha,by omega⟩

/-- **Assembly of `size_bounds` (quadratic form)** from the CON/SB split. -/
theorem size_bounds_quad_of_split (D E cD dD cE dE cC dC : Nat)
    (hfix : FixedPartBound D E) (hsrc : SourcePartBound cD dD cE dE) (hbits : RefBitsBound cC dC) :
    SizeBoundsQuadStatement := by
  apply size_bounds_quad_of_facet_bounds cD (dD+D) cE (dE+E) cC dC _
    (fun x src o H hx hr => hbits x src H hx o hr)
  intro x src o H hx hr f hf
  have hxi := ReliefSelection.reliefParameter_bounds (H x)
  obtain ⟨cs,hlen,hrun,hcyc,_,_,hsplice⟩ :=
    reference_decomposition x src hx (compressionBits (H x)) (1/power (reliefExponent (H x))) o hr
  rw [hsplice,splice_mem] at hf
  rcases hf with hs|hf
  · exact facetBound_mono _ _ _ _ f (hsrc x src H hx o hr f hs) (by omega) (by omega)
  · exact facetBound_mono _ _ _ _ f
      (hfix x src hx _ hxi.1 hxi.2 o.environment cs hlen hrun hcyc f (List.mem_of_mem_drop hf))
      (by omega) (by omega)

end ConvexUnfolding.SectionI.Con
