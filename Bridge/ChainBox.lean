import Bridge.ChainReference
import Bridge.RoofTip

namespace Bridge.Chain.Cuts
open SingleCut Plan Padded ConvexUnfolding.SectionC
open ConvexUnfolding.SectionI.TheoremT (RBox)
open SourceReferenceGradients SourcePlacement DyadicBounds Lean.Grind
open Patch
noncomputable section
variable {ι : Type} {d : Problem ι} {p q L : Nat}

private theorem plain_box (x : Sample) (z : Roof.zone x) : RBox (samplePoint x) := by
  have u : centerY ≤ 1 := by decide +kernel
  have v := fixed_center_bounds.1
  have w := radius_le_one 353
  obtain ⟨a,b,c,e⟩ := z
  refine ⟨by change (1/2 : Rat).abs ≤ 2; decide +kernel, ?_, ?_⟩
  · change x.1.abs ≤ 2
    rw [Rat.abs_of_nonneg (by grind only : 0 ≤ x.1)]
    grind only
  · change x.2.abs ≤ 4
    rw [Rat.abs_of_nonneg (Rat.le_of_lt c)]
    grind only

private theorem tip_box (x z : Sample) (u : Rat) (hx : Roof.zone x) (hz : Roof.zone z)
    (gap : 0 < x.1-z.1) (small : x.1-z.1 ≤ 1/4)
    (rise : 0 ≤ u ∧ u ≤ radius 353) : RBox (Faces.tip x z u) := by
  obtain ⟨_,b,B,_⟩ := Split.denominator gap small
  have low : 0 ≤ ExtraAngle.beta x.1 z.1 := by grind only
  have one : centerY ≤ 1 := by decide +kernel
  have zero := fixed_center_bounds.1
  have tiny := radius_le_one 353
  obtain ⟨a₁,a₂,a₃,a₄⟩ := hx
  obtain ⟨b₁,b₂,b₃,b₄⟩ := hz
  have hi (s : Rat) (h : 0 ≤ s) (k : s ≤ 2) :
      0 ≤ ExtraAngle.beta x.1 z.1 * s ∧ ExtraAngle.beta x.1 z.1 * s ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_right B h
    exact ⟨Rat.mul_nonneg low h,by grind only⟩
  refine ⟨?_,?_,?_⟩
  · change (ExtraAngle.extra x.1 z.1).1.abs ≤ 2
    rw [(ExtraAngle.projection _ _).1,Rat.abs_of_nonneg (by grind only)]
    grind only
  · change (ExtraAngle.extra x.1 z.1).2.abs ≤ 2
    have eq : (ExtraAngle.extra x.1 z.1).2 = ExtraAngle.beta x.1 z.1*(x.1+z.1) := by
      rw [(ExtraAngle.projection _ _).2, ExtraAngle.beta, ExtraAngle.alpha]
      grind
    have bound := hi (x.1+z.1) (by grind only) (by grind only)
    rw [eq,Rat.abs_of_nonneg bound.1]
    grind only
  · change (ExtraAngle.beta x.1 z.1*(x.2+z.2)+u).abs ≤ 4
    have bound := hi (x.2+z.2) (by grind only) (by grind only)
    rw [Rat.abs_of_nonneg (by grind only)]
    grind only

theorem source_box (fine : Precision d p q L) (v : Point d) : RBox (point d p q v) := by
  have plain (m : v ∈ Sequence.order d) (h : onColumn d v) : RBox (point d p q v) := by
    have mem := List.mem_filter.mpr ⟨m,h⟩
    rw [on_column d v mem]
    exact plain_box _ (Roof.column_zone d fine mem)
  rcases List.mem_cons.mp (Sequence.listed d v) with rfl|m
  · change RBox SourceCurvatureCycle.origin
    unfold RBox; decide +kernel
  rcases List.mem_cons.mp m with rfl|m
  · change RBox SourceCurvatureCycle.port
    unfold RBox; decide +kernel
  cases v with
  | Y l =>
    obtain ⟨a,b,e⟩ := pair_in_column d l
    have x : Vertex.P l ∈ column d := by rw [e]; simp
    have y : Vertex.Q l ∈ column d := by rw [e]; simp
    have gap : (source d p q (.P l)).1 - (source d p q (.Q l)).1 = radius p := by
      rw [on_line d fine _ x,on_line d fine _ y,split_gap]
    have low : 1000 ≤ p := by have := fine.fine; omega
    have u := Roof.lifted (p:=p) (split_gap d l) low ⟨unit_pos d,unit_le d⟩ (Roof.compression d fine)
    rw [point]
    exact tip_box _ _ _ (Roof.column_zone d fine x) (Roof.column_zone d fine y)
      (gap.symm ▸ radius_pos p) (by rw [gap]; exact Rat.le_trans (radius_mono 1000 p low) (by decide +kernel)) u
  | _ => exact plain m rfl

theorem variable_box (fine : Precision d p q L) (H : Nat → Rat) (i : Nat)
    (hi : i < 3+count d) : RBox (points d p q H i) := by
  rw [points,positions,ite_eq_left hi,vertex]
  split
  · change RBox (samplePoint (rootY,0))
    unfold RBox; decide +kernel
  · exact source_box fine _

end
end Bridge.Chain.Cuts
