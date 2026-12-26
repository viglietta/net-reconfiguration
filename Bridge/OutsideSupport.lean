import Bridge.RoofTip
import Bridge.FixedBody

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionE RationalArea
open SourceComparisonBounds SourceComparisonPyramid
open SourceReferenceGradients SourcePlacement DyadicBounds
open SourceCurvatureCycle SectionD.SourceFanReferenceSupport PointwiseStellarAlgebra
open SingleCut Plan Bridge.Chain Bridge.Chain.Patch Padded Lean.Grind

variable {ι : Type} (d : Problem ι) {p q L : Nat}

theorem extra (h : Precision d p q L) (l : ι × Bool) {f : Facet} (ok : inside f) :
    signedSide f (point d p q (.Y l)) < 0 := by
  have xp : Vertex.P l ∈ column d ∧ Vertex.Q l ∈ column d := by
    obtain ⟨a,b,e⟩ := pair_in_column d l
    rw [e]; simp
  have gap : (source d p q (.P l)).1 - (source d p q (.Q l)).1 = radius p := by
    rw [on_line d h _ xp.1,on_line d h _ xp.2,split_gap]
  have small : 1000 ≤ p := by have := h.fine; omega
  have b := radius_mono 1000 _ small
  have c : radius 1000 ≤ 1/4 := by decide +kernel
  exact tip ok (column_zone d h xp.1) (column_zone d h xp.2) (by rw [gap]; exact radius_pos _)
    (by rw [gap]; exact Rat.le_trans b c) (lifted (split_gap d l) small
      ⟨unit_pos d,unit_le d⟩ (compression d h))

theorem strict (h : Precision d p q L) {f : Facet} (ok : inside f)
    (v : Point d) (mem : v ∈ Sequence.order d) :
    signedSide f (point d p q v) < 0 := by
  have col (on : onColumn d v) : signedSide f (samplePoint (source d p q v)) < 0 := by
    obtain ⟨a,b,c,u⟩ := column_zone d h (List.mem_filter.mpr ⟨mem,on⟩)
    have lt : radius 353 < comparisonHeight/2 := by decide +kernel
    exact sample ok _ a b c (by grind only)
  have nd := Sequence.full d
  have nl := (List.nodup_cons.mp nd).1
  have nr := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
  cases v with
  | left => exact False.elim (nl (List.mem_cons_of_mem _ mem))
  | right => exact False.elim (nr mem)
  | Y l => exact extra d h l ok
  | _ => exact col rfl

open SectionI.FixedSupportCompletion LiteralStellarBirth
theorem outside (h : Precision d p q L) {out : List EFacet} (support : FixedSupports out)
    {i : Nat} {f : EFacet} (hf : out[i]? = some f) (kept : 1 ≤ i)
    (v : Point d) (mem : v ∈ Sequence.order d) :
    signedSide (f.value 0) (point d p q v) < 0 := by
  obtain ⟨_,_,a,b,c,plane,apex,_⟩ := support
  have s := (plane i f hf).1
  have neg := apex i f hf kept
  exact strict d h ⟨(s _ a).1,(s _ b).1,(s _ c).1,Rat.le_of_lt neg,
    .inr (.inr (.inr neg))⟩ v mem

open SectionH.FixedSupport SectionI.Con.RefSem SectionC.HistoryPlan
open LiteralBodyCertificate AnalyticCircuit PointwiseEvaluation PointwiseSpatialArea
theorem exterior {n : Nat} (I : Instance n) (H : Nat) (h : Precision I.problem p q L) :
    let N := count I.problem
    let J := FixedReference.J I
    let t := T I.problem
    ∃ (out : List EFacet) (cert : Certificate),
      FixedSupports out ∧ checkBody out = some cert ∧ SemanticBounds out cert ∧
      LabelFn (out.map refFacet) FixedGuardData.labels14 (FixedReference.shape N J t H) ∧
      (∀ v, v < 901 → FixedReference.shape N J t H v = FixedReference.point N J t H v) ∧
      (∀ i f, out[i]? = some f → 1 ≤ i → ∀ v ∈ Sequence.order I.problem,
        signedSide (f.value 0) (point I.problem p q v) < 0) ∧
      ∀ s, InDomain cert.domain (s*s) → ∀ f ∈ out,
        PointwiseStellarAlgebra.Good s (f.value (s*s)) ∧
        (physicalArea f).eval (s*s) = some (value (s*s) (physicalArea f)) ∧
        0 < value (s*s) (physicalArea f) ∧ IsSpatialArea s f (value (s*s) (physicalArea f)) := by
  intro N J t
  obtain ⟨out,cert,s,check,sem,lab,matchPoints,area⟩ := FixedReference.fixed N J t H
    (LoadScale.J_positive _ _ _) (LoadScale.J_le _ _ _)
  exact ⟨out,cert,s,check,sem,lab,matchPoints,fun _ _ read kept =>
    outside I.problem h s read kept,area⟩
end Bridge.Roof
