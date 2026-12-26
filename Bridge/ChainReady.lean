import Bridge.ChainPullback
import Bridge.GuardReady

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter
open SectionC.DyadicBounds SingleCut
open GuardErrors

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {p q L : Nat} {D : BinaryTarget.Data} {M : Mesh}
  {mask : List Bool}

theorem unit_lower (two : 2 ≤ d.labels.length) :
    radius (2*Padded.count d + 600) ≤ unit d := by
  have bound : (Padded.T d : Rat) ≤ power (2*Padded.count d) := by
    unfold power
    exact_mod_cast bound_T d two
  have pos : 0 < (Padded.T d : Rat) :=
    Rat.natCast_pos.mpr (LoadScale.positive _ _ _)
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [unit_T,radius_plus]
  have step := Rat.mul_le_mul_of_nonneg_left bound (radius_nonneg (2*Padded.count d))
  rw [radius_power] at step
  have key := Rat.mul_le_mul_of_nonneg_left step (radius_nonneg 600)
  grind only

theorem loss_bound {a b : Nat} {B c : Rat}
    (pos : 0 < c) (lo : 0 ≤ B) (size : B ≤ power a)
    (small : c ≤ radius (a+a+(b+4)+10)) :
    CornerBounds.loss c (shifted B) < radius b := by
  have lim : 0 ≤ shifted B ∧ shifted B ≤ 5*power a := by
    unfold shifted
    have := power_one_le a
    grind only
  have aa := Rat.mul_le_mul_of_nonneg_right lim.2 lim.1
  have ab := Rat.mul_le_mul_of_nonneg_left lim.2 (show 0 ≤ 5*power a by
    have := power_nonneg a; grind only)
  have cc := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans aa ab) (Rat.le_of_lt pos)
  have pp := Rat.mul_nonneg (power_nonneg a) (power_nonneg a)
  have m := Rat.mul_le_mul_of_nonneg_right small pp
  have eq : radius (a+a+(b+4)+10)*(power a*power a) = radius b * radius 14 := by
    rw [show a+a+(b+4)+10 = b+14+(a+a) by omega,radius_plus (b+14),
      Rat.mul_assoc,← power_add,radius_power,Rat.mul_one,radius_plus]
  rw [eq,show radius 14 = 1/16384 by decide +kernel] at m
  have := radius_pos b
  unfold CornerBounds.loss
  grind

def digits (n b : Nat) := max (2*n+607) b + 4

variable {n H C A k : Nat} {Q : Nat → RationalArea.Q3}

theorem ready (I : Instance n)
    (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (fine : Precision I.problem p q L) (base : unit_base D)
    (close : Close D (GuardReady.chart I p q H) Q C A k)
    (route : RouteValid M mask (traversal M mask)) (conn : Joined reg mask) (b : Nat)
    (enough : Enough M.faces.length C A k (digits (Padded.count I.problem) b)) :
    let h := fixedHeights (Padded.count I.problem) H I
    ∃ X Lay V B,
      InFrame I.problem D M mask p q h X Lay V (t k) B ∧
      t k ≤ 1 ∧ 2 * CornerBounds.loss (t k) B < unit I.problem/64 ∧
      CornerBounds.loss (t k) B < radius b := by
  intro h
  obtain ⟨r,rd,_,_,rt,_⟩ := GuardReady.expansion I reg fine base close route _ enough
  obtain ⟨X,Lay,V,frame⟩ := pullback reg route fine conn h r
  have small := r.small
  rw [rd,digits] at small
  have bound := loss_bound r.bound.pos r.bound.rad r.size small
  rw [rt] at frame bound
  have u := unit_lower fine.two
  have low := radius_mono _ _ (Nat.le_max_left (2*Padded.count I.problem+607) b)
  have high := radius_mono _ _ (Nat.le_max_right (2*Padded.count I.problem+607) b)
  rw [show 2*Padded.count I.problem+607 = 2*Padded.count I.problem+600+7 by omega,
    radius_plus _ 7,show radius 7 = 1/128 by decide +kernel] at low
  exact ⟨X,Lay,V,shifted r.B,frame,t_le k,by grind,by grind only⟩

end
end Bridge.Chain.Cuts
