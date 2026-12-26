import Bridge.ChainWindow

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter SectionC.DyadicBounds
open SingleCut GuardErrors

noncomputable section
set_option maxHeartbeats 800000
variable {m n H C A k p q L f : Nat} {Q : Nat → RationalArea.Q3}
    {D : BinaryTarget.Data} {M : Mesh} {mask : List Bool}

abbrev frameBits (M : Mesh) (C A : Nat) := GuardBudget.bits (precision M.faces.length C A)

def Windows (I : Instance n) (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (p q H C A k f : Nat) : Prop :=
  let h := fixedHeights (Padded.count I.problem) H I
  ∀ mask, RouteValid M mask (traversal M mask) → (frameOf reg).Locked mask →
    ∀ X Lay V B, InFrame I.problem D M mask p q h X Lay V (t k) B →
    B ≤ 5*power (frameBits M C A) →
    ∀ c, (c = 0 ∨ c = 1 ∨ c = 2) →
      Nonempty (Window I.problem D M mask p q (FixedReference.J I) f c h Lay V)

variable (I : Instance n) (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (fine : Precision I.problem p q L) (base : unit_base D)
    (close : Close D (GuardReady.chart I p q H) Q C A k)
    (enough : Enough M.faces.length C A k (digits (Padded.count I.problem)
      (fractionBits (Padded.count I.problem) f + 150)))

include reg fine base close enough

theorem sized (route : RouteValid M mask (traversal M mask)) (conn : Joined reg mask) :
    let h := fixedHeights (Padded.count I.problem) H I
    ∃ X Lay V B,
      InFrame I.problem D M mask p q h X Lay V (t k) B ∧
      B ≤ 5*power (frameBits M C A) ∧
      t k ≤ 1 ∧ 2 * CornerBounds.loss (t k) B < unit I.problem/64 ∧
      CornerBounds.loss (t k) B < radius (fractionBits (Padded.count I.problem) f + 150) := by
  intro h
  let b := fractionBits (Padded.count I.problem) f + 150
  obtain ⟨r,rd,_,_,rt,ra⟩ := GuardReady.expansion I reg fine base close route _ enough
  obtain ⟨X,Lay,V,frame⟩ := pullback reg route fine conn h r
  have small := r.small
  rw [rd,digits] at small
  have bound := loss_bound r.bound.pos r.bound.rad r.size small
  rw [rt] at frame bound
  have size : shifted r.B ≤ 5*power (frameBits M C A) := by
    change r.a = frameBits M C A at ra
    rw [← ra,shifted]
    have := power_one_le r.a
    have := r.size
    grind only
  have u := unit_lower fine.two
  have low := radius_mono _ _ (Nat.le_max_left (2*Padded.count I.problem+607) b)
  have high := radius_mono _ _ (Nat.le_max_right (2*Padded.count I.problem+607) b)
  rw [show 2*Padded.count I.problem+607 = 2*Padded.count I.problem+600+7 by omega,
    radius_plus _ 7,show radius 7 = 1/128 by decide +kernel] at low
  exact ⟨X,Lay,V,shifted r.B,frame,size,t_le k,by grind,by grind only⟩

theorem root_data (rows : Padded.Labels I.problem m) (test : Masks.Mask m → Bool)
    (edges : Sequence.Matches I.problem rows (frameOf reg))
    (windows : Windows I reg p q H C A k f) :
    ChainRoots.Data I.problem rows test (Sequence.numbering I.problem rows
      (frameOf reg) test (Sequence.frame_size I.problem _ rfl) edges) p q L := by
  have hj : 1 ≤ FixedReference.J I := LoadScale.J_positive _ _ _
  have split := FixedReference.split I
  refine ⟨fine,?_,?_,?_⟩
  · intro a route locked yes
    obtain ⟨X,Lay,V,B,frame,size,small,gap,prec⟩ :=
      sized I reg fine base close enough route locked.conn
    obtain ⟨w⟩ := windows _ route locked X Lay V B frame size 2 (.inr (.inr rfl))
    exact Window.third reg route fine locked frame rows test small gap prec hj split yes w
  · intro a route locked top _
    obtain ⟨X,Lay,V,B,frame,size,small,gap,prec⟩ :=
      sized I reg fine base close enough route locked.conn
    obtain ⟨w⟩ := windows _ route locked X Lay V B frame size 0 (.inl rfl)
    have h := Window.side_result reg route fine locked frame rows test small gap prec hj split
      (.inl rfl) w edges _ (branch_sides reg rows test edges a route locked top).1
    have e : allowance I.problem 0 = Padded.T I.problem + Padded.h I.problem := by
      change 1*Padded.T I.problem + _ = _
      rw [Nat.one_mul]
    rw [e] at h
    exact h
  · intro a route locked top _
    obtain ⟨X,Lay,V,B,frame,size,small,gap,prec⟩ :=
      sized I reg fine base close enough route locked.conn
    obtain ⟨w⟩ := windows _ route locked X Lay V B frame size 1 (.inr (.inl rfl))
    exact Window.side_result reg route fine locked frame rows test small gap prec hj split
      (.inr rfl) w edges _ (branch_sides reg rows test edges a route locked top).2

end
end Bridge.Chain.Cuts
