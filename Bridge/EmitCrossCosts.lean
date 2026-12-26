import Bridge.EmitCrossRows

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter SectionI SectionI.Ext SectionI.PropW
open SectionJ.Canonical SectionJ.Registered SectionC.DyadicBounds
open SingleCut Chain.Cuts
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 440000
set_option exponentiation.threshold 1024

theorem margin_bound {T : Rat} {N : Nat} (pos : 0 < T) (upper : T ≤ power N) :
    radius (N+N+1998) ≤ radius 1997/(2*(T*T)) := by
  have h := Rat.mul_pos (show (0:Rat)<2 by decide) (Rat.mul_pos pos pos)
  apply Rat.le_of_mul_le_mul_right _ h
  rw [Rat.div_mul_cancel (Rat.ne_of_gt h)]
  have s := Rat.mul_le_mul_of_nonneg_right upper (Rat.le_of_lt pos)
  have t := Rat.mul_le_mul_of_nonneg_left upper (power_nonneg N)
  have u := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans s t) (radius_nonneg (N+N+1998))
  rw [← power_add,Chain.radius_plus,Rat.mul_comm (radius (N+N)),Rat.mul_assoc _ _ (power _),
    radius_power,Rat.mul_one] at u
  have e : radius 1998 * 2 = radius 1997 := by
    rw [show 1998 = 1997+1 by rfl,Chain.radius_plus,show radius 1 = 1/2 by decide +kernel]
    grind only
  rw [Chain.radius_plus,Rat.mul_comm (radius (N+N)),Rat.mul_comm 2,
    ← Rat.mul_assoc,← e]
  exact Rat.mul_le_mul_of_nonneg_right u (by decide)

theorem input_error {ι : Type} (d : Problem ι) (L : Nat) :
    Chain.error d L ≤ radius 600/(1000000*(Padded.T d:Rat)*power L) := by
  have pos : 0 < (Padded.T d:Rat) := Rat.natCast_pos.mpr (LoadScale.positive _ _ _)
  have den := Rat.mul_pos (Rat.mul_pos (show (0:Rat) < 1000000 by decide) pos) (power_pos L)
  apply Rat.le_of_mul_le_mul_right _ den
  unfold Chain.error
  rw [Rat.div_mul_cancel (Rat.ne_of_gt den),Rat.mul_assoc,
    Rat.mul_comm (1000000*(Padded.T d:Rat)),← Rat.mul_assoc (radius L),
    radius_power,Rat.one_mul,← Rat.mul_assoc,Rat.div_mul_cancel (by decide),Chain.unit_T]
  exact Rat.le_refl

variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh}
    (I : Instance n) (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf))

def offset : Rat :=
  (RowOwnership.physicalWeight (ExteriorFrame.frame reg.join) (ExteriorRoute.outside reg.join)
    I rfl a j : Rat) - Padded.T I.problem

theorem offset_bound (fit : fits I reg a j) : (offset I reg a j).abs ≤ (Padded.h I.problem:Rat) := by
  unfold fits Assembled.inRange at fit
  dsimp only at fit
  let w := RowOwnership.physicalWeight (ExteriorFrame.frame reg.join) (ExteriorRoute.outside reg.join)
    I rfl a j
  have low : Padded.T I.problem ≤ w + Padded.h I.problem := Nat.sub_le_iff_le_add.mp fit.1
  have high : w ≤ Padded.T I.problem + Padded.h I.problem := fit.2
  have l : (Padded.T I.problem:Rat) ≤ (w:Rat) + Padded.h I.problem := by exact_mod_cast low
  have u : (w:Rat) ≤ (Padded.T I.problem:Rat) + Padded.h I.problem := by exact_mod_cast high
  change ((w:Rat) - Padded.T I.problem).abs ≤ _
  by_cases h : 0 ≤ (w:Rat) - Padded.T I.problem
  · rw [Rat.abs_of_nonneg h]; grind only
  · rw [← Rat.abs_neg,Rat.abs_of_nonneg (by grind only)]; grind only

def Drift (U : Nat → Fin 3 → Q2) (L : Nat) (W : Rat) : Prop :=
  ∀ c ∈ CanB.candFlat, c.2.2.1 ≠ 0 → ∀ r ∈ c.2.2.2, ∀ s,
    checkedSign (contactCoefficients nominalSlots c r) = some s →
      Shift.shifted (Shift.poly c r s) (rowSign s * Shift.delta c r)
        (offset I reg a j) W (FixedReference.J I) (Padded.T I.problem) ≤
      rowSign s * value U c.2.1 c.1 (contactRow c r) +
        Shift.error (Padded.T I.problem) (Chain.error I.problem L)

def protection (N : Nat) := 2*N + 2*N + 1998

theorem drift_margins {U : Nat → Fin 3 → Q2} {L : Nat} {W : Rat}
    (fit : fits I reg a j) (two : 2 ≤ I.problem.labels.length)
    (space : 2*Padded.count I.problem+1397 ≤ L)
    (win : WWindow (Padded.T I.problem) W) (h : Drift I reg a j U L W) :
    Margins U (radius (protection (Padded.count I.problem))) := by
  have upper : (Padded.T I.problem:Rat) ≤ power (2*Padded.count I.problem) := by
    unfold power
    exact_mod_cast Chain.bound_T I.problem two
  have pos : 0 < (Padded.T I.problem:Rat) := Rat.natCast_pos.mpr (LoadScale.positive _ _ _)
  intro c hc nz r hr s sign
  let cmp : Shift.Comparison (rowSign s * value U c.2.1 c.1 (contactRow c r)) :=
    ⟨c,r,hc,nz,hr,s,sign,Padded.h I.problem,FixedReference.J I,Padded.T I.problem,
     offset I reg a j,W,Chain.error I.problem L,2*Padded.count I.problem,L,
     LoadScale.J_positive _ _ _,FixedReference.split I,offset_bound I reg a j fit,
     win,upper,space,input_error I.problem L,h c hc nz r hr s sign⟩
  exact Rat.le_trans (margin_bound pos upper) (Rat.le_of_lt cmp.margin)

end
end Bridge.Forward
