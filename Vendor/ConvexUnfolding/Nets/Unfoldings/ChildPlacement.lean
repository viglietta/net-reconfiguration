module

public import ConvexUnfolding.Nets.Unfoldings.AcceptedUnfolding

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Soundness of deterministic child placement without nonoverlap

The explicit opposite-side formula realizes the supplied Gram data whenever
the inherited hinge length agrees. No pairwise-disjoint development is assumed.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SpatialDevelopmentCertificate

theorem dot_hinge_left (u : Point Rat) (a b : Rat) :
    dot u (hinge u a b) = a * sq u := by
  unfold sq dot hinge
  grind

theorem det_hinge_left (u : Point Rat) (a b : Rat) :
    det u (hinge u a b) = b * sq u := by
  unfold det hinge sq dot
  grind

/-- The actual formula has the required dot product, squared length, and side. -/
theorem oppositeTip_sound (a b p : Point Rat) (g t δ : Rat)
    (hp : orient a b p ≠ 0) (hδ : 0 < δ)
    (harea : δ*δ = sq (sub b a)*t-g*g) :
    dot (sub b a) (sub (oppositeTip a b p g δ) a) = g ∧
    sq (sub (oppositeTip a b p g δ) a) = t ∧
    orient a b (oppositeTip a b p g δ) = (if 0 < orient a b p then -δ else δ) ∧
    Opposite a b p (oppositeTip a b p g δ) := by
  let u := sub b a
  let d : Rat := if 0 < orient a b p then -δ else δ
  have hu : sq u ≠ 0 := hinge_length_nonzero a b p hp
  have he : sub (oppositeTip a b p g δ) a = hinge u (g/sq u) (d/sq u) := by
    change sub (add a (hinge u (g/sq u) (d/sq u))) a = _
    apply Prod.ext <;> unfold sub add <;> simp only <;> grind
  have hg : dot u (sub (oppositeTip a b p g δ) a) = g := by
    rw [he, dot_hinge_left]
    grind
  have hd : det u (sub (oppositeTip a b p g δ) a) = d := by
    rw [he, det_hinge_left]
    grind
  have hdsq : d*d = δ*δ := by
    unfold d
    split <;> grind
  have ht : sq (sub (oppositeTip a b p g δ) a) = t := by
    have hl := lagrange u (sub (oppositeTip a b p g δ) a)
    rw [hg, hd, hdsq] at hl
    change δ*δ = sq u*t-g*g at harea
    grind
  have ho : orient a b (oppositeTip a b p g δ) = d := hd
  refine ⟨hg, ht, ho, ?_⟩
  unfold Opposite
  rw [ho]
  unfold d
  split <;> grind

/-- Each computed child realizes its metric and chooses the opposite hinge side. -/
theorem placeChild_sound (parent : Triangle Rat) (left right : Fin 3) (data : MetricData)
    (hedge : left ≠ right) (hparent : Nondegenerate parent)
    (hvalid : ValidMetric data) (hdelta : data.delta ≠ 0)
    (hshared : sq (sub (corner parent right) (corner parent left)) = data.s) :
    Realizes (placeChild parent left right data) data ∧
    Nondegenerate (placeChild parent left right data) ∧
    Opposite (corner parent left) (corner parent right)
      (corner parent (remaining left right)) (placeChild parent left right data).c := by
  have hn := hingeView_nondegenerate parent left right hedge hparent
  have harea : positiveDelta data.delta * positiveDelta data.delta =
      sq (sub (corner parent right) (corner parent left))*data.t-data.p*data.p := by
    rw [positiveDelta_square, hshared]
    exact hvalid.2
  have htip := oppositeTip_sound (corner parent left) (corner parent right)
    (corner parent (remaining left right)) data.p data.t (positiveDelta data.delta)
    hn (positiveDelta_pos data.delta hdelta) harea
  have hm : Realizes (placeChild parent left right data) data := by
    simp only [Realizes, placeChild, embed_self]
    exact ⟨hshared, htip.1, htip.2.1⟩
  exact ⟨hm, metric_nondegenerate _ _ hvalid hdelta hm, htip.2.2.2⟩

end ConvexUnfolding.SectionJ.Development

#print axioms ConvexUnfolding.SectionJ.Development.oppositeTip_sound
#print axioms ConvexUnfolding.SectionJ.Development.placeChild_sound
