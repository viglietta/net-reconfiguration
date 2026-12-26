import Bridge.Joining

namespace Bridge.Correct
open SingleCut Padded ConvexUnfolding SectionC
open SourceReferenceGradients SourceSlopeOrder SourceReferenceCurvature
open SourcePlacement SourceCurvatureCycle DyadicBounds
open Chain Chain.Patch Lean.Grind
set_option maxHeartbeats 500000
open SectionI SectionI.Val RationalArea SectionC.CircuitBounds GuardErrors
noncomputable section
variable {N A k : Nat} {g h : Line} {x : Sample}

def fourth (k : Nat) := t k * t k

theorem fourth_pos (k : Nat) : 0 < fourth k := Rat.mul_pos (t_pos k) (t_pos k)

theorem fourth_le (k : Nat) : fourth k ≤ t k := by
  have h := Rat.mul_le_mul_of_nonneg_left (t_le k) (Rat.le_of_lt (t_pos k))
  rw [Rat.mul_one] at h
  exact h

theorem Small.norm (m : Small g) :
    0 ≤ LineCorrection.Q g.m g.c ∧ LineCorrection.Q g.m g.c ≤ 2 := by
  obtain ⟨⟨lo,hi⟩,⟨a,b⟩⟩ := m
  have v := Rat.mul_nonneg a a
  have m1 := Rat.mul_nonneg (show 0 ≤ 1+g.m by grind only) (show 0 ≤ 1-g.m by grind only)
  have m2 := Rat.mul_le_mul_of_nonneg_right b a
  have m3 : 0 ≤ g.m*g.m := by
    by_cases h : 0 ≤ g.m
    · exact Rat.mul_nonneg h h
    · have u := Rat.mul_nonneg (show 0 ≤ -g.m by grind only) (show 0 ≤ -g.m by grind only)
      grind only
  unfold LineCorrection.Q
  grind only

theorem Small.ready (m : Small g) (k : Nat) :
    LineCorrection.a (Con.squeezeOf k) g.m g.c ≤ 1/2 := by
  have u := Rat.mul_le_mul_of_nonneg_left m.norm.2 (Rat.le_of_lt (t_pos k))
  have r := t_le k
  unfold LineCorrection.a
  unfold t at u r
  grind only

def budget (g h : Line) (k : Nat) :=
  LineCorrection.tolerance (Con.squeezeOf k) g.m g.c h.m h.c

private theorem sq_le {a : Rat} (b : 0 ≤ a ∧ a ≤ 2) :
    0 ≤ a^2 ∧ a^2 ≤ 4 := by
  have n := Rat.mul_nonneg b.1 b.1
  have v := Rat.mul_le_mul_of_nonneg_right b.2 b.1
  have u := b.2
  grind

theorem budget_bound (l : Small g) (r : Small h) (k : Nat) :
    0 ≤ budget g h k ∧ budget g h k ≤ 2*fourth k := by
  let s := (LineCorrection.Q g.m g.c)^2 + (LineCorrection.Q h.m h.c)^2
  obtain ⟨i,j⟩ := sq_le l.norm
  obtain ⟨u,v⟩ := sq_le r.norm
  have e : 0 ≤ s ∧ s ≤ 8 := by unfold s; grind only
  have eq : budget g h k = fourth k * s / 4 := by
    unfold budget LineCorrection.tolerance s fourth t
    grind
  have a := Rat.mul_nonneg (Rat.le_of_lt (fourth_pos k)) e.1
  have b := Rat.mul_le_mul_of_nonneg_left e.2 (Rat.le_of_lt (fourth_pos k))
  grind only

theorem Joint.stable_gap (j : Joint N g h x) (fine : 2*N + 605 ≤ 2*k) :
    1 * budget g h k ≤ (h.m-g.m)/2 := by
  have lo := j.gap
  have adj : t k ≤ radius (2*N+603) * (1/4) := by
    rw [t_eq,← show radius 2 = 1/4 by decide +kernel,← radius_plus]
    exact radius_mono _ _ fine
  have a := (budget_bound j.left j.right k).2
  have b := fourth_le k
  grind only

theorem Joint.reserve (j : Joint N g h x) (a : 2*N + 606 ≤ A) (k : Nat) :
    8*fourth k ≤ (h.m-g.m) * deviation A k := by
  have gap := j.gap
  have v := Rat.mul_le_mul_of_nonneg_right gap (power_nonneg A)
  have e := Rat.mul_le_mul_of_nonneg_left (power_mono (2*N+603+3) A a)
    (radius_nonneg (2*N+603))
  rw [power_add,← Rat.mul_assoc,radius_power,show power 3 = 8 by decide] at e
  have l : 8 ≤ (h.m-g.m) * power A := by grind only
  rw [deviation,← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt (fourth_pos k))

end
end Bridge.Correct
