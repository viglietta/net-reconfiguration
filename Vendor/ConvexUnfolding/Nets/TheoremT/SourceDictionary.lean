module

public import ConvexUnfolding.Nets.Fibers.Kappa
public import ConvexUnfolding.Nets.Unfoldings.SourceFanLabels
public import ConvexUnfolding.Nets.Fibers.StrainDecomposition
public import ConvexUnfolding.Nets.Heights.Transition

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual reference gradients are the constructor's dictionary gradients

The equality is derived from successful constructor reads and the actual
reference point store. It is valid for every emitted face, including source
faces, without a separate gradient-correctness hypothesis.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open HistoryPlan KeyedInterpreter ExprSafety LiteralStellarBirth
open SourceReferenceRows SourceCurvatureCycle
open ConvexUnfolding.SectionB.FiniteSchedule

theorem readFaces_mem_payload (st : State) (ls : List Labels) (fs : List EFacet)
    (hr : readFaces st ls=some fs) (q : Labels) (hq : q∈ls) :
    ∃ f, readFacet st q=some f := by
  obtain ⟨hl,hzip⟩ := Con.readFaces_zip st ls fs hr
  obtain ⟨i,hi,hqi⟩ := List.mem_iff_getElem.mp hq
  have hf : i<fs.length := by omega
  have hz : i<(ls.zip fs).length := by simp only [List.length_zip]; omega
  have hm := List.getElem_mem hz
  rw [List.getElem_zip] at hm
  exact ⟨fs[i],by simpa only [hqi] using hzip _ hm⟩

theorem refPoint_readFacet (o : BinarySourceAssembly.Output) (L : Nat)
    (hr : readFaces (Con.pointStore o L) (Con.facetLabels o)=some o.facets)
    (hd : ∀ v, (Con.pointStore o L).points v=none ↔ ¬v<Con.vertexCount o)
    (q : Labels) (f : EFacet) (hf : readFacet (Con.pointStore o L) q=some f) :
    Con.refPoint o q.1=(f.value 0).p0 ∧
      Con.refPoint o q.2.1=(f.value 0).p1 ∧
      Con.refPoint o q.2.2=(f.value 0).p2 := by
  obtain ⟨h0,h1,h2,_⟩ := (DictionaryAlgebra.readFacet_some _ _ _).mp hf
  have hv : ∀ v p, (Con.pointStore o L).points v=some p → v<Con.vertexCount o := by
    intro v p hp
    by_cases h : v<Con.vertexCount o
    · exact h
    · have hn := (hd v).mpr h
      rw [hp] at hn
      cases hn
  refine ⟨?_,?_,?_⟩
  · rw [Val.refPoint_value,Con.vertexE3_of_store o _ hr _ _ h0 (hv _ _ h0)]
    rfl
  · rw [Val.refPoint_value,Con.vertexE3_of_store o _ hr _ _ h1 (hv _ _ h1)]
    rfl
  · rw [Val.refPoint_value,Con.vertexE3_of_store o _ hr _ _ h2 (hv _ _ h2)]
    rfl

theorem gradient_refPoint (o : BinarySourceAssembly.Output) (q : Labels) :
    Ext.gradient (Ext.refP o) (Ext.refH o) q=
      graphGradient (Con.refPoint o q.1) (Con.refPoint o q.2.1) (Con.refPoint o q.2.2) := rfl

theorem dictionary_gradient_of_mem (o : BinarySourceAssembly.Output) (L : Nat)
    (hr : readFaces (Con.pointStore o L) (Con.facetLabels o)=some o.facets)
    (hd : ∀ v, (Con.pointStore o L).points v=none ↔ ¬v<Con.vertexCount o)
    (q : Labels) (hq : q∈Con.facetLabels o) :
    Ext.gradient (Ext.refP o) (Ext.refH o) q=dictionaryGradient (Con.pointStore o L) q := by
  obtain ⟨f,hf⟩ := readFaces_mem_payload _ _ _ hr q hq
  obtain ⟨h0,h1,h2⟩ := refPoint_readFacet o L hr hd q f hf
  rw [gradient_refPoint,h0,h1,h2]
  simp only [dictionaryGradient,hf,facetGradient]

/-- The gradient dictionary binding for any actual emitted face of one fixed output. -/
theorem reference_dictionary_gradient (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (q : Labels)
    (hq : q∈SourceReferenceSplice.fullLabels (srcN x)) :
    Ext.gradient (Ext.refP o) (Ext.refH o) q=
      dictionaryGradient (Con.pointStore o (compressionBits (H x))) q := by
  obtain ⟨o',ho',_,hn,_,_,_,hr,_,_,_,_,hd,_⟩ := Con.construct_spec x src hx
    (compressionBits (H x)) (1/DyadicBounds.power (reliefExponent (H x)))
  have he : o'=o := Option.some.inj (ho'.symm.trans href)
  subst o'
  apply dictionary_gradient_of_mem o _ hr hd q
  simpa only [Con.facetLabels,hn] using hq

#print axioms reference_dictionary_gradient
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
