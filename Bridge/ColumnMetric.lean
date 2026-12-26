import Bridge.ColumnAreas

namespace Bridge.Concrete
open SingleCut Plan Padded ConvexUnfolding SectionC SectionI RationalArea Val
open Chain GuardReady GuardErrors SourceReferenceGradients SourcePlacement
open DyadicBounds CircuitBounds
noncomputable section
set_option maxHeartbeats 440000

private theorem flat (k A : Nat) (P : Q3) (hz : P.z = 0) :
    VBounded (sub3 (unscale k P) P) (deviation A k) := by
  have nn := Rat.mul_nonneg (power_nonneg A) (Rat.le_of_lt (Correct.fourth_pos k))
  have zero := bounded_zero (deviation A k) nn
  simp only [VBounded,sub3,unscale,hz,Rat.div_def,Rat.zero_mul,Rat.sub_self]
  exact ⟨zero,zero,zero⟩

variable {n : Nat} (I : Instance n) (p q H k : Nat) {L A : Nat}
  (fine : Precision I.problem p q L)
  (a : 2*count I.problem + 606 ≤ A) (u : 2*count I.problem + 605 ≤ 2*k)
  (tip : ∀ l, VBounded (sub3 (unscale k (Correct.apex I.problem p q (Con.squeezeOf k) l).tip)
    (Patch.point I.problem p q (.Y l))) (deviation A k))

include fine a u tip in
theorem source_error (v : Point I.problem) :
    VBounded (sub3 (unscale k (Correct.point I.problem p q (Con.squeezeOf k) v))
      (Patch.point I.problem p q v)) (deviation A k) := by
  by_cases m : v ∈ column I.problem
  · rw [Correct.on_column _ _ _ _ _ m,Patch.on_column _ _ m]
    exact Correct.spine_bound I.problem fine a u m
  · have listed := Sequence.listed I.problem v
    rw [column,List.mem_filter] at m
    simp only [List.mem_cons] at listed
    rcases listed with rfl|rfl|h
    · exact flat k A SourceCurvatureCycle.origin rfl
    · exact flat k A SourceCurvatureCycle.port rfl
    · cases v with
      | Y l => exact tip l
      | _ => exact False.elim (m ⟨h,rfl⟩)

include fine a u tip in
theorem column_error (i : Nat) (hi : i < 3+count I.problem) :
    VBounded (sub3 (corrected I p q H k i) (chart I p q H i)) (deviation A k) := by
  rw [column_value I p q H k i hi,chart,Cuts.points,Patch.positions,ite_eq_left hi]
  by_cases e : i = 2
  · subst i
    exact flat k A (samplePoint (rootY,0)) rfl
  · obtain ⟨v,rfl⟩ := Sequence.cover I.problem i hi e
    rw [Correct.decode,Patch.decode]
    exact source_error I p q k fine a u tip v

include fine in
theorem full_metric (aa : 8*p+80 ≤ A) (kk : 2*p+16 ≤ k)
    (hd : (certificate I H).domain ≤ 2*k) (ha : (certificate I H).error ≤ A)
    (enough : Enough (faces I) (bits I p q H) A k (Disk.digits (2*count I.problem)))
    (tip : ∀ l, VBounded (sub3 (unscale k (Correct.apex I.problem p q (Con.squeezeOf k) l).tip)
      (Patch.point I.problem p q (.Y l))) (deviation A k)) :
    Metric I p q H k (tail I H k) A (corrected I p q H k) := by
  have := fine.fine
  exact metric I p q H k hd ha enough
    (column_error I p q H k fine (by omega) (by omega) tip)

end
end Bridge.Concrete
