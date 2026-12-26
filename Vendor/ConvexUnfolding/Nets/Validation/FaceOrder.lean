module

public import ConvexUnfolding.Nets.Validation.Areas

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Face order of the frozen body, and Theorem V reduced to its open obligations

Module `ConvexUnfolding.Nets.Validation.FaceOrder`.

**What is proved.**
* `pairwise_lex_of_sorted`, `faces_lex`: the face labels of `Con.physicalBody H x` are strictly
  lexicographic as soon as the sorted label triples of `fullLabels N` are pairwise distinct
  (CON's sortedness by `recordLE` plus the permutation in `Con.physicalBody_spec`).
* `theoremV_of_rows`: `TheoremVSpec (Con.bodyData H)` for every `H`, from exactly these
  hypotheses: (D) distinct sorted triples of `fullLabels N`; and, at the reference `o`, a gap `δ`
  and bound `B` with (G) every face row of the reference has gap `δ` (Proposition V4),
  (C) a link cycle at every vertex, (B) the scaled reference is bounded by `B ≥ e`,
  (K) `336·e·B² < s·δ`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.RationalArea ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI.Interface (W)

theorem lex_of_labelLE (f g : FacetLabel) (h : Con.labelLE f g=true) (hne : f≠g) : FacetOrder.Lex f g := by
  unfold Con.labelLE at h
  unfold FacetOrder.Lex
  simp only [decide_eq_true_eq] at h
  obtain ⟨a,b,c⟩ := f
  obtain ⟨a',b',c'⟩ := g
  simp only [ne_eq,FacetLabel.mk.injEq] at hne
  simp only at h ⊢
  omega

/-- Sorted records with pairwise distinct label triples are strictly lexicographic. -/
theorem pairwise_lex_of_sorted (l : List (FacetLabel × Rat))
    (hs : l.Pairwise (fun r t => Con.recordLE r t=true)) (hnd : (l.map Prod.fst).Nodup) :
    (l.map Prod.fst).Pairwise FacetOrder.Lex := by
  have h1 : (l.map Prod.fst).Pairwise (fun f g => Con.labelLE f g=true) := List.pairwise_map.mpr hs
  exact (h1.and hnd).imp (fun h => lex_of_labelLE _ _ h.1 h.2)

/-- **Face order of the frozen body.** On every valid word the face labels of
`Con.physicalBody H x` are strictly lexicographic, provided the sorted label triples of
`fullLabels N` are pairwise distinct (the combinatorial content of CON's open item 4). -/
theorem faces_lex (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (hdist : ((SectionD.SourceReferenceSplice.fullLabels (Interface.srcN x)).map Con.sortLabel).Nodup) :
    ((Con.physicalBody H x).faces.map Prod.fst).Pairwise FacetOrder.Lex := by
  obtain ⟨o,hr,_⟩ := Con.reference_spec H x src hx
  obtain ⟨o',hp,_,_,_,_,_,hread,_⟩ :=
    Con.construct_spec x src hx (SectionB.FiniteSchedule.compressionBits (H x))
      (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))
  have e : o'=o := Option.some.inj (hp.symm.trans hr)
  subst e
  have hsp := Con.physicalBody_spec H x src hx o' hr
  apply pairwise_lex_of_sorted _ hsp.2.2.2.2.2.2.1
  have hperm := hsp.2.2.2.2.2.1.map Prod.fst
  rw [hperm.nodup_iff,List.map_map]
  have hfl := hsp.2.2.2.2.2.2.2.2.1
  have hl : (Con.facetLabels o').length=o'.facets.length := (Con.readFaces_zip _ _ _ hread).1
  have hz : ((Con.facetLabels o').zip o'.facets).map (Prod.fst ∘ Con.facetRecord
      (Con.squeezeOf (Con.schedule H x).k))=(Con.facetLabels o').map Con.sortLabel := by
    have : (Prod.fst ∘ Con.facetRecord (Con.squeezeOf (Con.schedule H x).k))=
        Con.sortLabel ∘ Prod.fst := by funext p; rfl
    rw [this,←List.map_map,List.map_fst_zip (by omega)]
  rw [hz,hfl]
  exact hdist

/-- **Theorem V reduced to its open obligations** (for every `H`). -/
theorem theoremV_of_rows (H : W → Nat)
    (hdist : ∀ x src, BinarySource.parse x=some src →
      ((SectionD.SourceReferenceSplice.fullLabels (Interface.srcN x)).map Con.sortLabel).Nodup)
    (hrows : ∀ x src o, BinarySource.parse x=some src → Con.reference H x=some o →
      ∃ δ B : Rat,
        (∀ f, f∈(Con.physicalBody H x).faces.map Prod.fst →
          f.a<f.b ∧ f.b<f.c ∧ f.c<(refList o).length ∧ GapTri (refList o) f.a f.b f.c δ) ∧
        (∀ a, a<(refList o).length → ∃ cyc, LinkCycle ((Con.physicalBody H x).faces.map Prod.fst) a cyc) ∧
        (∀ v, v<Con.vertexCount o → VBounded (scaleZ (squeezeAt H x) (Con.refPoint o v)) B) ∧
        errAt H x o≤B ∧ 336*errAt H x o*B*B<squeezeAt H x*δ) :
    Interface.TheoremVSpec (Con.bodyData H) := by
  apply theoremV_of_gap H
  intro x src o hx hr
  obtain ⟨δ,B,hg,hc,hb,he,hk⟩ := hrows x src o hx hr
  refine ⟨δ,B,⟨?_,faces_lex H x src hx (hdist x src hx),hg,hc⟩,hb,he,hk⟩
  simp only [refList,List.length_map,List.length_range]
  delta Con.vertexCount
  omega

end ConvexUnfolding.SectionI.Val
