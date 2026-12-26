module

public import ConvexUnfolding.Nets.Validation.RefCells

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# (G) for the actual construction, and `Val.theoremV`

Module `ConvexUnfolding.Nets.Validation.RefRows`.

**What is proved** (every `H`, every valid word `x`, `o = Con.reference H x`):
* `reference_cells`: the hypotheses of `ConvexUnfolding.Nets.Validation.RefCells` hold for the actual reference, with
  `P = Con.refPoint o`, `out` = F's fixed output (CON's `reference_decomposition` /
  `actual_fixed_supports`), `hts` = the actual source heights, and `C` = the spliced cell list
  `splice (referenceCells cs) (macroCells …)`. The cells read their
  facets from the keyed point store (`Con.vertexE3_of_store`, `refPoint_value`); source cells get
  their reference corners from `macro_source_reference_values` (`fan_corners`); fixed
  cells are rotations of `out[forward i]` with `forward i ≠ 0` for `i ≥ 1`; every facet has nonzero
  edge cross product at `u = 0` from the positive physical-area sign row of `checkBody`
  (`SemanticBounds` at `u = 0`).
* `refPoint_inj`, `reference_rows`: the two hypotheses of `theoremV_of_signedSide`.
* **`theoremV`**: `Interface.TheoremVSpec (Con.bodyData H)` with the exact the design notes type
  `theorem theoremV (H : W → Nat) (hH : ∀ x, 1 ≤ H x) : Interface.TheoremVSpec (Con.bodyData H)`.
  (`hH` is not needed: the statement holds for every `H`.)

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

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

theorem mem_zip_map {α β γ : Type} (l : List α) (f : α → β) (g : α → γ) (a : α) (ha : a∈l) :
    (f a,g a)∈(l.map f).zip (l.map g) := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with rfl|h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem mem_drop_ofFn {N : Nat} (g : Fin N → Cell) (c : Cell) (hc : c∈(List.ofFn g).drop 1) :
    ∃ i : Fin N, 1≤i.val ∧ g i=c := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hc
  rw [List.getElem_drop,List.getElem_ofFn] at he
  have hj' : 1+j<N := by simp only [List.length_drop,List.length_ofFn] at hj; omega
  exact ⟨⟨1+j,hj'⟩,by simp,he⟩

theorem reorderCell_facet {N : Nat} (cs : List Cell) (hlen : cs.length=N) (fw : Fin N → Fin N)
    (tn : Fin N → CyclicHistory.Turn) (i : Fin N) :
    (ReorderedEmission.reorderCell cs hlen fw tn i).facet=
      CyclicHistory.rotate (tn i) (ReorderedEmission.cellAt cs hlen (fw i)).facet := rfl

theorem reorderCell_labels {N : Nat} (cs : List Cell) (hlen : cs.length=N) (fw : Fin N → Fin N)
    (tn : Fin N → CyclicHistory.Turn) (i : Fin N) :
    (ReorderedEmission.reorderCell cs hlen fw tn i).labels=
      HistoryPlan.rotateLabels (tn i) (ReorderedEmission.cellAt cs hlen (fw i)).labels := rfl

set_option maxRecDepth 20000 in
theorem inverseAt_zero : ReferenceOrderChecks.inverseAt 0=0 := by decide +kernel

theorem forward_ne_zero (i : Fin 1798) (hi : 1≤i.val) : 1≤(ReferenceOrderChecks.forward i).val := by
  have hv := ReferenceOrderChecks.row_valid i.val i.isLt
  delta ReferenceOrderChecks.forward
  dsimp only
  apply Classical.byContradiction
  intro h
  have h0 : (ReferenceOrderChecks.rowAt i.val).1=0 := by omega
  have := hv.2.2.2.1
  rw [h0,inverseAt_zero] at this
  omega

/-- **The cell hypotheses of `ConvexUnfolding.Nets.Validation.RefCells` for the actual reference.** -/
theorem reference_cells (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) :
    ∃ (out : List LiteralStellarBirth.EFacet) (hts : List Sample) (C : List Cell),
      FixedSupports out ∧
      (∀ (i : Nat) (f : LiteralStellarBirth.EFacet), out[i]?=some f → 1≤i →
        ∀ q, q∈hts → signedSide (f.value 0) (samplePoint q)<0) ∧
      YOrder (rootY,0) hts ∧ hts.length=Con.nOf o ∧
      (∀ c, c∈C → Con.refPoint o c.labels.1=(c.facet.value 0).p0 ∧
        Con.refPoint o c.labels.2.1=(c.facet.value 0).p1 ∧ Con.refPoint o c.labels.2.2=(c.facet.value 0).p2) ∧
      (∀ c, c∈C → c.labels.1<901+Con.nOf o ∧ c.labels.2.1<901+Con.nOf o ∧ c.labels.2.2<901+Con.nOf o) ∧
      (∀ v, v<901+Con.nOf o → ∃ c, c∈C ∧ (v=c.labels.1 ∨ v=c.labels.2.1 ∨ v=c.labels.2.2)) ∧
      (∀ c, c∈C → SrcCell out hts (Con.nOf o) c ∨ FixCell out (Con.nOf o) c) ∧
      (∀ c, c∈C → sq3 (cross3 (sub3 (c.facet.value 0).p1 (c.facet.value 0).p0)
        (sub3 (c.facet.value 0).p2 (c.facet.value 0).p0))≠0) ∧
      C.map Cell.labels=SourceReferenceSplice.fullLabels (Con.nOf o) := by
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
  refine ⟨cs.map Cell.facet,SourceConstructor.sourceHeights o.compiled.target
    (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
    (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
      (SectionB.FiniteSchedule.compressionBits (H x))),
    SourceReferenceSplice.splice (ReferenceEmission.referenceCells cs hlen)
      (SourceReferenceSplice.macroCells o.environment o.compiled.target
        (SectionB.FiniteSchedule.compressionBits (H x)) o.compiled.weights
        (SourceFinitePrecision.initialBits o.compiled.target o.compiled.weights.length
          (SectionB.FiniteSchedule.compressionBits (H x)))),hsup,hc1,
    SourceRootedFan.actual_heights_order _ _ _ hN hTs _,hhl,?_,?_,?_,?_,?_,?_⟩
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
  · -- labels are vertex labels
    intro c hc
    obtain ⟨r0,r1,r2,_⟩ := (DictionaryAlgebra.readFacet_some _ _ _).mp (hC.2 c hc)
    have lt : ∀ v e, (Con.pointStore o (SectionB.FiniteSchedule.compressionBits (H x))).points v=some e →
        v<Con.vertexCount o := by
      intro v e he
      apply Classical.byContradiction
      intro hn
      rw [(hdom v).mpr hn] at he
      cases he
    exact ⟨lt _ _ r0,lt _ _ r1,lt _ _ r2⟩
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
  · -- non-collinear corners
    intro c hc
    have hfm : c.facet∈o.facets := by
      rw [hsplice,←hmf,←SourceReferenceSplice.splice_map]
      exact List.mem_map_of_mem hc
    have hs0 := (hsem 0 (AnalyticCircuit.domain_zero _)).2.2
      ⟨LiteralBodyCertificate.physicalArea c.facet,true⟩
      (List.mem_flatMap.mpr ⟨c.facet,hfm,List.mem_cons_self⟩)
    obtain ⟨v,hv,hpos⟩ := hs0
    have hd := PointwiseEvaluation.eval_defined 0 _ v hv
    apply cross_ne_of_area
    rw [hd.2]
    exact hpos
  · rw [SourceReferenceSplice.splice_map,ReferenceEmission.referenceCells_labels _ cs hlen hl',hml]
    rfl

/-- **(G1)** Injectivity of the reference vertex map. -/
theorem refPoint_inj (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) :
    ∀ v w, v<Con.vertexCount o → w<Con.vertexCount o → Con.refPoint o v=Con.refPoint o w → v=w := by
  obtain ⟨out,hts,C,hsup,hc1,hY,hlen,hP,_,hcov,hcls,_,_⟩ := reference_cells H x src hx o hr
  exact cells_inj (Con.nOf o) (Con.refPoint o) out hts C hsup hc1 hY hlen hP hcov hcls

/-- **(G2)** Every constructed face has a reference facet with corners at its labels, nonzero
edge cross product and vertex support over all `901+N` reference vertices. -/
theorem reference_rows (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) :
    ∀ f, f∈(Con.physicalBody H x).faces.map Prod.fst →
      ∃ F : SectionC.PointwiseStellarAlgebra.Facet,
        F.p0=Con.refPoint o f.a ∧ F.p1=Con.refPoint o f.b ∧ F.p2=Con.refPoint o f.c ∧
        sq3 (cross3 (sub3 (Con.refPoint o f.b) (Con.refPoint o f.a))
          (sub3 (Con.refPoint o f.c) (Con.refPoint o f.a)))≠0 ∧
        ∀ v, v<Con.vertexCount o → signedSide F (Con.refPoint o v)≤0 ∧
          (signedSide F (Con.refPoint o v)=0 ↔
            Con.refPoint o v=F.p0 ∨ Con.refPoint o v=F.p1 ∨ Con.refPoint o v=F.p2) := by
  obtain ⟨out,hts,C,hsup,hc1,_,hlen,hP,hlab,hcov,hcls,hnc,hCl⟩ := reference_cells H x src hx o hr
  obtain ⟨o',hr',_,hn,_⟩ := Con.reference_spec H x src hx
  have e : o'=o := Option.some.inj (hr'.symm.trans hr)
  subst e
  intro f hf
  have hf' := (faces_perm H x src hx).mem_iff.mp hf
  unfold FL at hf'
  rw [←hn,←hCl,List.map_map] at hf'
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf'
  obtain ⟨p0,p1,p2⟩ := hP c hc
  obtain ⟨l0,l1,l2⟩ := hlab c hc
  have hsc := cells_support (Con.nOf o') (Con.refPoint o') out hts C hsup hc1 hlen hP hcov hcls c hc
  exact row_of_cell (901+Con.nOf o') (Con.refPoint o') c.labels.1 c.labels.2.1 c.labels.2.2 (c.facet.value 0)
    p0.symm p1.symm p2.symm l0 l1 l2 (hnc c hc) hsc

set_option linter.unusedVariables false in
/-- **Theorem V**, for every height function `H`. -/
theorem theoremV (H : W → Nat) (hH : ∀ x, 1≤H x) : Interface.TheoremVSpec (Con.bodyData H) :=
  theoremV_of_signedSide H (fun x src o hx hr => refPoint_inj H x src hx o hr)
    (fun x src o hx hr => reference_rows H x src hx o hr)

end ConvexUnfolding.SectionI.Val
