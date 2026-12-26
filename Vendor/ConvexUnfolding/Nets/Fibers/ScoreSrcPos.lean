module

public import ConvexUnfolding.Nets.Validation.RefRows
public import ConvexUnfolding.Nets.Fibers.ScoreSource

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Source positions of the reference (`hposS` of `SRoot.hqx_root01` / `hqx_root2`)

Proved, for every height function `H`, every valid word `x` and `o` with `Con.reference H x = some o`
(`N = Con.nOf o`, `T = o.compiled.target`, `L = compressionBits (H x)`):

* `reference_cells_hts`: VAL's `Val.reference_cells` (`ConvexUnfolding.Nets.Validation.RefRows`) with the source heights
  explicit, `hts = srcHts H x o = SourceConstructor.sourceHeights T L weights (initialBits T N L)`
  (a trimmed copy of VAL's proof: only the conjuncts used below; VAL's statement is unchanged);
* `refPoint_source`: `Con.refPoint o (285+i) = samplePoint ((srcHts H x o).getD i (0,0))` for `i < N`
  (via `Val.vertex_class`);
* `refP_source`: `Ext.refP o (285+i) = (1/2, literalSourceY N T L i)` for `i < N` (with
  `SSrc.sample_y`);
* `hposS_ref`: the hypothesis `hposS` of `SRoot.hqx_root01`/`hqx_root2` for `pos = Ext.refP o`,
  `weights = o.compiled.weights`, `T = o.compiled.target`, `L = compressionBits (H x)`.

Nothing else is assumed; this is the source analogue of `RefSem.footprint_reference` (REF covers only
the non-source labels).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.SPos

open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionC.SourceReferenceGradients (Sample samplePoint YOrder)
open ConvexUnfolding.SectionC.SourcePlacement (rootY)
open ConvexUnfolding.SectionD.SourceFanReferenceSupport (signedSide VertexSupport)
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.FixedGuardData (labels14)
open ConvexUnfolding.SectionI.FixedSupportCompletion (FixedSupports)
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionI.Val

/-- The actual source heights of the reference output `o` at `L = compressionBits (H x)`. -/
def srcHts (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) : List Sample :=
  SourceConstructor.sourceHeights o.compiled.target (SectionB.FiniteSchedule.compressionBits (H x))
    o.compiled.weights (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
      (SectionB.FiniteSchedule.compressionBits (H x)))

/-- `Val.reference_cells` with the source heights explicit (a trimmed copy of VAL's proof; the
conjuncts not needed for the source points are dropped). -/
theorem reference_cells_hts (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) :
    ∃ (out : List LiteralStellarBirth.EFacet) (C : List Cell),
      FixedSupports out ∧
      (∀ c, c∈C → Con.refPoint o c.labels.1=(c.facet.value 0).p0 ∧
        Con.refPoint o c.labels.2.1=(c.facet.value 0).p1 ∧ Con.refPoint o c.labels.2.2=(c.facet.value 0).p2) ∧
      (∀ v, v<901+Con.nOf o → ∃ c, c∈C ∧ (v=c.labels.1 ∨ v=c.labels.2.1 ∨ v=c.labels.2.2)) ∧
      (∀ c, c∈C → SrcCell out (srcHts H x o) (Con.nOf o) c ∨ FixCell out (Con.nOf o) c) := by
  have hro : Interface.referenceOf Con.relief x (SectionB.FiniteSchedule.compressionBits (H x))
      (1/DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))=some o := hr
  have hxi0 : (0:Rat)≤1/DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)) :=
    DyadicBounds.radius_nonneg _
  have hxi1 : 1/DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x))≤1 :=
    DyadicBounds.radius_le_one _
  obtain ⟨cs,hlen,hrun,hcyc,hl,hframe,hsplice⟩ := Con.reference_decomposition x src hx _ _ o hro
  obtain ⟨p,hp,_,_,_,_,hkey,hread,_,_,_,hsem,hdom,_,_⟩ := Con.construct_spec x src hx
    (SectionB.FiniteSchedule.compressionBits (H x))
    (1/DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))
  have e := Con.output_unique _ _ _ o p hro hp
  subst e
  obtain ⟨_,_,hwl,_,hN,hw,hs,hTs,_⟩ := Con.source_link x src hx _ _ o hro
  obtain ⟨cs',_,hcyc',_,_,hsup,hc1,hc2⟩ := Con.actual_fixed_supports x src hx _ _ hxi0 hxi1 o hro
  have hcs : cs'.map Cell.facet=cs.map Cell.facet := Option.some.inj (hcyc'.symm.trans hcyc)
  rw [hcs] at hsup hc1 hc2
  have hl' : cs.map Cell.labels=labels14.map (HistoryPlan.mapLabels (sourceShift o.compiled.weights.length)) := by
    rw [hwl]; exact hl
  have ho : KeyedInterpreter.history (MacroStores.initial o.environment o.compiled.weights.length)
      (FixedAssociation.fixedOperations o.compiled.weights.length
        (Con.relief (Interface.srcN x) (Interface.srcT x)
          (1/DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))))=some o.fixedState := by
    rw [hwl]; exact hkey
  have hC := SourceReferenceSplice.splice_frame o.environment o.compiled.target
    (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
    (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
      (SectionB.FiniteSchedule.compressionBits (H x))) _ cs o.fixedState hlen ho hl' hframe hN
  have hmf := SourceReferenceSplice.macroCells_facets o.environment o.compiled.target
    (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
    (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
      (SectionB.FiniteSchedule.compressionBits (H x)))
  have hml := SourceReferenceSplice.macroCells_labels o.environment o.compiled.target
    (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
    (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
      (SectionB.FiniteSchedule.compressionBits (H x)))
  have hvals := SourceFanReferenceSupport.macro_source_reference_values o.environment hrun o.compiled.target
    (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights hN hTs hw hs
  have hvs := SourceFanReferenceSupport.actual_source_fan_reference_support o.environment hrun o.compiled.target
    (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights hN hTs hw hs
  have hhl := SourceConstructor.sourceHeights_length o.compiled.target
    (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
    (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
      (SectionB.FiniteSchedule.compressionBits (H x)))
  refine ⟨cs.map Cell.facet,
    SourceReferenceSplice.splice (ReferenceEmission.referenceCells cs hlen)
      (SourceReferenceSplice.macroCells o.environment o.compiled.target
        (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
        (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
          (SectionB.FiniteSchedule.compressionBits (H x)))),hsup,?_,?_,?_⟩
  · -- corners are the reference points of the labels
    intro c hc
    obtain ⟨r0,r1,r2,_⟩ := (DictionaryAlgebra.readFacet_some _ _ _).mp (hC.2 c hc)
    have lt : ∀ v e, (Con.pointStore o (SectionB.FiniteSchedule.compressionBits (H x))).points v=some e →
        v<Con.vertexCount o := by
      intro v e he
      apply Classical.byContradiction
      intro hn
      rw [(hdom v).mpr hn] at he
      cases he
    refine ⟨?_,?_,?_⟩
    · rw [refPoint_value,Con.vertexE3_of_store o _ hread _ _ r0 (lt _ _ r0)]; rfl
    · rw [refPoint_value,Con.vertexE3_of_store o _ hread _ _ r1 (lt _ _ r1)]; rfl
    · rw [refPoint_value,Con.vertexE3_of_store o _ hread _ _ r2 (lt _ _ r2)]; rfl
  · -- cover
    intro v hv
    obtain ⟨q,hq,hc⟩ := Con.fullLabels_cover (Con.nOf o) v hv
    have hCl : (SourceReferenceSplice.splice (ReferenceEmission.referenceCells cs hlen)
        (SourceReferenceSplice.macroCells o.environment o.compiled.target
          (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
          (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
            (SectionB.FiniteSchedule.compressionBits (H x))))).map Cell.labels=
        SourceReferenceSplice.fullLabels (Con.nOf o) := by
      rw [SourceReferenceSplice.splice_map,ReferenceEmission.referenceCells_labels _ cs hlen hl',hml]
      rfl
    rw [←hCl] at hq
    obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hq
    refine ⟨c,hcm,?_⟩
    rcases hc with h|h|h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · -- classification
    intro c hc
    rcases (SourceReferenceSplice.splice_mem _ _ c).mp hc with hsrc|hfix
    · left
      have hsf : c.facet∈SourceRootedFan.macroSourceFan o.environment o.compiled.target
          (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
          (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
            (SectionB.FiniteSchedule.compressionBits (H x))) := by
        rw [←hmf]; exact List.mem_map_of_mem hsrc
      have hz := mem_zip_map _ Cell.labels (fun c : Cell => c.facet.value 0) c hsrc
      have hle : SourceRows.labels 2 285 o.compiled.weights.length=
          SourceRows.labels 2 285 (SourceConstructor.sourceHeights o.compiled.target
            (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
            (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
              (SectionB.FiniteSchedule.compressionBits (H x)))).length := by rw [hhl]
      rw [hml]  at hz
      have hm2 : (SourceReferenceSplice.macroCells o.environment o.compiled.target
          (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
          (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
            (SectionB.FiniteSchedule.compressionBits (H x)))).map (fun c : Cell => c.facet.value 0)=
          (SourceFanReferenceSupport.faces (rootY,0) (SourceConstructor.sourceHeights o.compiled.target
            (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
            (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
              (SectionB.FiniteSchedule.compressionBits (H x))))).map SourceFanReferenceSupport.Face.facet := by
        rw [←hvals,←hmf,List.map_map]; rfl
      rw [hm2,hle] at hz
      obtain ⟨g0,g1,g2⟩ := fan_corners _ (rootY,0) 2 285 (by decide) (by decide) _ _ hz
      have hlab : c.labels∈SourceRows.labels 2 285 (Con.nOf o) := by
        have := List.mem_map_of_mem (f := Cell.labels) hsrc
        rw [hml] at this; exact this
      exact ⟨hlab,g0,g1,g2,fun p hp => hc2 p hp c.facet hsf,hvs c.facet hsf⟩
    · right
      have hfix' : c∈(List.ofFn (ReorderedEmission.reorderCell cs hlen ReferenceOrderChecks.forward
          ReferenceEmission.turn)).drop 1 := hfix
      obtain ⟨i,hi,rfl⟩ := mem_drop_ofFn _ c hfix'
      have hk := forward_ne_zero i hi
      have hcl := ReferenceEmission.cellAt_labels _ cs hlen hl' (ReferenceOrderChecks.forward i)
      refine ⟨?_,(ReferenceOrderChecks.forward i).val,ReferenceEmission.turn i,
        ReferenceOrderChecks.terminalAt (ReferenceOrderChecks.forward i).val,
        (ReorderedEmission.cellAt cs hlen (ReferenceOrderChecks.forward i)).facet,hk,?_,
        ReferenceEmission.terminal_lookup (ReferenceOrderChecks.forward i),?_,
        reorderCell_facet _ _ _ _ i⟩
      · intro j hj
        have hmem : ReorderedEmission.reorderCell cs hlen ReferenceOrderChecks.forward ReferenceEmission.turn i∈
            ReferenceEmission.referenceCells cs hlen := List.mem_of_mem_drop hfix
        have hq := List.mem_map_of_mem (f := Cell.labels) hmem
        rw [ReferenceEmission.referenceCells_labels _ cs hlen hl'] at hq
        have hfree := SourceReferenceSplice.fixedLabels_source_free _ j hj _ hq
        refine ⟨fun h => hfree ?_,fun h => hfree ?_,fun h => hfree ?_⟩ <;> rw [h] <;> simp [KeyedInterpreter.corners]
      · have hb : (ReferenceOrderChecks.forward i).val<cs.length := by
          rw [hlen]; exact (ReferenceOrderChecks.forward i).isLt
        rw [List.getElem?_map,List.getElem?_eq_getElem hb]
        rfl
      · rw [reorderCell_labels,hcl]; rfl

/-- **The reference point of a source label is its sample point.** -/
theorem refPoint_source (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) (hi : i < Con.nOf o) :
    Con.refPoint o (285+i) = samplePoint ((srcHts H x o).getD i (0,0)) := by
  obtain ⟨out,C,hsup,hP,hcov,hcls⟩ := reference_cells_hts H x src hx o hr
  have hlen : (srcHts H x o).length = Con.nOf o :=
    SourceConstructor.sourceHeights_length _ _ _ _
  rcases vertex_class (Con.nOf o) (Con.refPoint o) out (srcHts H x o) C hsup hP hcov hcls (285+i)
      (by omega) with ⟨_,_,h⟩|⟨hn,_⟩
  · rw [h, show 285 + i - 285 = i from by omega]
  · exact absurd ⟨by omega, by omega⟩ hn

/-- **Source positions:** `Ext.refP o (285+i) = (1/2, y_i)` with `y_i = literalSourceY N T L i`. -/
theorem refP_source (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) (hi : i < o.compiled.weights.length) :
    Ext.refP o (285+i) = (1/2, SourcePlacement.literalSourceY o.compiled.weights.length o.compiled.target
      (SectionB.FiniteSchedule.compressionBits (H x)) i) := by
  have h := refPoint_source H x src hx o hr i hi
  have hy := Fib.SSrc.sample_y o.compiled.target (SectionB.FiniteSchedule.compressionBits (H x))
    o.compiled.weights (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
      (SectionB.FiniteSchedule.compressionBits (H x))) i hi
  unfold Ext.refP
  rw [h]
  unfold srcHts
  rw [← hy]
  rfl

/-- **`hposS`** of `SRoot.hqx_root01` / `hqx_root2` at `pos = Ext.refP o`. -/
theorem hposS_ref (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) :
    ∀ i, i < o.compiled.weights.length → Ext.refP o (285 + i) = (1/2, SourcePlacement.literalSourceY
      o.compiled.weights.length o.compiled.target (SectionB.FiniteSchedule.compressionBits (H x)) i) :=
  fun i hi => refP_source H x src hx o hr i hi

end ConvexUnfolding.SectionI.Fib.SPos
