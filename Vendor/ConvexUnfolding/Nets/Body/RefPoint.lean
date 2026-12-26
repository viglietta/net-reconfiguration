module

public import ConvexUnfolding.Nets.Body.FixedBridge
public import ConvexUnfolding.Nets.Body.LabelFn

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# CON's `refPoint` at the fixed labels is the label function of the fixed history

Module `ConvexUnfolding.Nets.Body.RefPoint`, namespace `ConvexUnfolding.SectionI.Con.RefSem`.

For every valid word `x`, every compression `L`, every parameter `xi` and the output
`o = Interface.referenceOf relief x L xi` (so in particular `Con.preliminary x` and
`Con.reference H x`), with `N = srcN x`:

* `store_nonsource`: at every non-source label the point store read by `construct` is the keyed
  fixed store (the source overlay writes only the labels `285 … 284+N`);
* **`refPoint_corner`**: `Con.refPoint o (sourceShift N j)` is the reference corner with label `j`
  of ANY facet of the inherited cyclic history output `out` (the one of CON's
  `reference_decomposition`) whose label triple in `labels14` carries `j`;
* **`refPoint_label`**: for every fixed label `j < 901`,
  `Con.refPoint o (sourceShift N j) = toQ3 (fixedPt (relief N T xi) j)` (`ConvexUnfolding.Nets.Body.LabelFn`);
* **`refPoint_outside`**: `Con.refPoint o v = 0` for `v ≥ 901 + N`;
* `notSrc_shift`: every non-source label `v < 901 + N` is `sourceShift N j` with `j < 901`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con.RefSem

open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionI.FixedSupportCompletion
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.KeyedInterpreter
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.PairedHistory (Cell)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

/-- A reference corner as a rational space point. -/
def toQ3 (p : RPt Rat) : RationalArea.Q3 := ⟨p.x,p.y,p.z⟩

theorem toQ3_x (p : RPt Rat) : (toQ3 p).x=p.x := rfl
theorem toQ3_y (p : RPt Rat) : (toQ3 p).y=p.y := rfl
theorem toQ3_z (p : RPt Rat) : (toQ3 p).z=p.z := rfl

/-- At a non-source label the overlaid point store is the keyed fixed store. -/
theorem store_nonsource (o : Output) (L : Nat) (v : Nat)
    (hv : v<285 ∨ 285+o.compiled.weights.length≤v) :
    (pointStore o L).points v=o.fixedState.points v := by
  unfold pointStore SectionD.SourceOverlay.macroOverlay SectionD.SourceOverlay.overlay
  apply SectionD.SourceRows.putPoints_outside
  intro r hr he
  have hb := SectionD.SourceRows.pointRows_bounds _ _ _ r hr
  rw [SourceReferenceGradients.tailGradients_length,SourceConstructor.sourceHeights_length] at hb
  omega

/-- A label of `vertexExpr` lies in the point store. -/
theorem vertexExpr_some_store (o : Output) (st : State)
    (hread : readFaces st (facetLabels o)=some o.facets) (v : Nat) (e : E3)
    (he : vertexExpr o v=some e) : st.points v=some e := by
  obtain ⟨_,hz⟩ := readFaces_zip st _ _ hread
  obtain ⟨p,hp,hc⟩ := List.exists_of_findSome?_eq_some he
  exact cornerOf_store st p.1 p.2 v e (hz p hp) hc

theorem refPoint_of_vertexExpr (o : Output) (v : Nat) (e : E3) (he : vertexExpr o v=some e) :
    refPoint o v=toQ3 (refPt e) := by
  unfold refPoint vertexE3
  rw [he]
  rfl

/-- **Reference points at fixed labels are reference corners of the cyclic history.** -/
theorem refPoint_corner (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (o : Output) (h : Interface.referenceOf relief x L xi=some o) :
    ∃ out : List EFacet, CircuitProgram.run [] MacroCircuitData.program=some o.environment ∧
      history (MacroCircuitLift.facets o.environment) (fixedActions (relief (srcN x) (srcT x) xi))=
        some out ∧
      ∀ (i : Nat) (f : EFacet) (t : Labels) (j : Nat) (p : RPt Rat), out[i]?=some f →
        labels14[i]?=some t → CornerAt (refFacet f) t j p →
        refPoint o (sourceShift (srcN x) j)=toQ3 p := by
  obtain ⟨cs,hlen,hrun,hcyc,hlab,hframe,_⟩ := reference_decomposition x src hx L xi o h
  obtain ⟨o',ho',_,hn,_,_,_,hread,_,_,_,_,hdom,hexpr,_⟩ := construct_spec x src hx L xi
  have e := output_unique _ _ _ o o' h ho'
  subst e
  refine ⟨cs.map Cell.facet,hrun,hcyc,?_⟩
  intro i f t j p hf ht hc
  rw [List.getElem?_map] at hf
  obtain ⟨c,hci,rfl⟩ := Option.map_eq_some_iff.mp hf
  have hl : (cs.map Cell.labels)[i]?=(labels14.map (mapLabels (sourceShift (srcN x))))[i]? := by
    rw [hlab]
  rw [List.getElem?_map,List.getElem?_map,hci,ht] at hl
  have hcl : c.labels=mapLabels (sourceShift (srcN x)) t := Option.some.inj hl
  have hrd := hframe.2 c (List.mem_of_getElem? hci)
  rw [hcl] at hrd
  obtain ⟨h0,h1,h2,_⟩ := (DictionaryAlgebra.readFacet_some _ _ _).mp hrd
  -- the fixed store holds a point `e` at `sourceShift N j` with reference corner `p`
  have hpt : ∃ e : E3, o.fixedState.points (sourceShift (srcN x) j)=some e ∧ refPt e=p := by
    rcases hc with ⟨hj,hp⟩|⟨hj,hp⟩|⟨hj,hp⟩
    · exact ⟨c.facet.p0,by rw [← hj]; exact h0,hp⟩
    · exact ⟨c.facet.p1,by rw [← hj]; exact h1,hp⟩
    · exact ⟨c.facet.p2,by rw [← hj]; exact h2,hp⟩
  obtain ⟨e,he,hep⟩ := hpt
  have hwl : o.compiled.weights.length=srcN x := hn
  have hns : sourceShift (srcN x) j<285 ∨ 285+o.compiled.weights.length≤sourceShift (srcN x) j := by
    rw [hwl]; unfold sourceShift; split <;> omega
  have hst : (pointStore o L).points (sourceShift (srcN x) j)=some e := by
    rw [store_nonsource o L _ hns]; exact he
  have hlt : sourceShift (srcN x) j<vertexCount o := by
    apply Classical.byContradiction
    intro hn'
    rw [(hdom _).mpr hn'] at hst
    cases hst
  rw [refPoint_of_vertexExpr o _ e ((hexpr _ hlt).trans hst),hep]

/-- **Reference points at the fixed labels, by label.** For every fixed label `j < 901`,
`Con.refPoint o (sourceShift N j)` is the point of `j` in the label replay `fixedPt` of the
actual relief `relief N T xi`. -/
theorem refPoint_label (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (o : Output) (h : Interface.referenceOf relief x L xi=some o)
    (j : Nat) (hj : j<901) :
    refPoint o (sourceShift (srcN x) j)=toQ3 (fixedPt (relief (srcN x) (srcT x) xi) j) := by
  obtain ⟨out,hrun,hh,hcor⟩ := refPoint_corner x src hx L xi o h
  have hlf := actual_labelFn o.environment hrun _ out hh
  obtain ⟨i,t,ht,hct⟩ := labels14_cover j hj
  have hlen : out.length=labels14.length := by
    rw [actual_length o.environment hrun _ out hh,final_face_count]
  have hi : i<out.length := by
    rw [hlen]; obtain ⟨h1,_⟩ := List.getElem?_eq_some_iff.mp ht; exact h1
  have hf : out[i]?=some out[i] := List.getElem?_eq_getElem hi
  have hfa : FacetAt (fixedPt (relief (srcN x) (srcT x) xi)) (refFacet out[i]) t :=
    rel2_getElem _ _ _ i _ t hlf (by rw [List.getElem?_map,hf]; rfl) ht
  obtain ⟨a0,a1,a2⟩ := hfa
  apply hcor i out[i] t j _ hf ht
  rcases hct with hc|hc|hc
  · exact Or.inl ⟨hc,by rw [a0,hc]⟩
  · exact Or.inr (Or.inl ⟨hc,by rw [a1,hc]⟩)
  · exact Or.inr (Or.inr ⟨hc,by rw [a2,hc]⟩)

/-- **Beyond the vertex range the reference point is zero.** -/
theorem refPoint_outside (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (L : Nat) (xi : Rat) (o : Output) (h : Interface.referenceOf relief x L xi=some o)
    (v : Nat) (hv : 901+srcN x≤v) : refPoint o v=⟨0,0,0⟩ := by
  obtain ⟨o',ho',_,hn,_,_,_,hread,_,_,_,_,hdom,_,_⟩ := construct_spec x src hx L xi
  have e := output_unique _ _ _ o o' h ho'
  subst e
  have hnone : vertexExpr o v=none := by
    cases he : vertexExpr o v with
    | none => rfl
    | some e =>
      have hs := vertexExpr_some_store o _ hread v e he
      have hn' : ¬v<vertexCount o := by unfold vertexCount; rw [hn]; omega
      rw [(hdom v).mpr hn'] at hs
      cases hs
  unfold refPoint vertexE3
  rw [hnone]
  rfl

/-- Every non-source label below `901 + N` is a shifted fixed label. -/
theorem notSrc_shift (N v : Nat) (hv : v<285 ∨ 285+N≤v) (hlt : v<901+N) :
    ∃ j, j<901 ∧ v=sourceShift N j := by
  rcases hv with hv|hv
  · exact ⟨v,by omega,by unfold sourceShift; simp [hv]⟩
  · refine ⟨v-N,by omega,?_⟩
    have hn : ¬v-N<285 := by omega
    unfold sourceShift
    simp only [hn,↓reduceIte]
    omega

end ConvexUnfolding.SectionI.Con.RefSem
