import Bridge.EmitRelay
import Bridge.EmitFixedSlots
import Bridge.EmitCross

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.Ext SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.Hol
open SectionJ.TheoremT SectionJ.TheoremT.SourcePhase SectionJ.Registered
open SingleCut Chain Chain.Cuts ColumnFaces
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 560000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q L H C A k f : Nat} {mask : List Bool}
open Fan
variable {a : SingleCut.Column.Seats (Sum (Fin n) Bool)}
    {j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)}
    (z : Scene I reg p q H C A k f (hinges I reg a j))
open SectionI.PropW SectionJ.Canonical SectionC.CircuitBounds SectionC.DyadicBounds

theorem nominal_drift (fine : Precision I.problem p q L)
    (c : ContactCode) (hc : c ∈ CanB.candFlat) (nz : c.2.2.1 ≠ 0)
    (r : RowCode) (hr : r ∈ c.2.2.2) :
    Bounded (value z.localSpeed c.2.1 c.1 (contactRow c r) -
      offset I reg a j * unit I.problem * Shift.delta c r -
      rowValue CanB.footP (height I H) nuC circumC 1 CanB.e0 c.2.1 c.1 (contactRow c r))
        (1984 * error I.problem L) := by
  obtain ⟨m,hm⟩ := compensated z fine
  let δ := offset I reg a j * unit I.problem
  have speed (i : Nat) (hi : i < 1797) (l : Nat) (hl : l < 3) :
      Box (sub2 (clean z.localSpeed m δ i (slot l))
        (nominalValue CanB.footP (height I H) nuC circumC 1 CanB.e0 i l))
        (31 * error I.problem L) := by
    have h := hm i hi (slot l)
    rw [show (slot l).val = l from Nat.mod_eq_of_lt hl] at h
    exact h
  have hvalue := value_decompose z.localSpeed m δ c hc nz r hr
  rw [hvalue,Rat.add_sub_cancel,value,rowValue,row_difference]
  obtain ⟨x,y⟩ := contact_face_bounds c hc
  obtain ⟨a,b,_⟩ := contact_row_bounds c hc r hr
  have h := det_box _ _ _ _ (row_info c hc nz r hr).2
    (box_sub _ _ _ _ (speed _ x r.2.1 b) (speed _ y r.1 a))
  have eq (E : Rat) : (2:Rat)*16*(31*E+31*E)=1984*E := by grind only
  rw [eq] at h
  exact h

private theorem signed_drift (s : Bool) (x y b d D E : Rat)
    (h : Bounded (x - d - y) (1984*E)) (k : (y-b).abs ≤ D) :
    rowSign s * b + rowSign s * d ≤ rowSign s * x + (D + 1984*E) := by
  have hk : -D ≤ y-b ∧ y-b ≤ D := by
    by_cases z : 0 ≤ y-b
    · rw [Rat.abs_of_nonneg z] at k; grind only
    · rw [← Rat.abs_neg,Rat.abs_of_nonneg (by grind only)] at k; grind only
  unfold Bounded at h
  cases s <;> simp only [rowSign] <;> grind

theorem drift (fine : Precision I.problem p q L) (W : Rat) :
    Drift I reg a j z.localSpeed L W := by
  intro c hc nz r hr s sign
  have checked := checkedSign_sound _ _ sign
  rw [rowMarginCheck,Bool.and_eq_true] at checked
  have eval := signedPoly_eval _ (parameters I) s W checked.1
  unfold Shift.shifted Shift.poly Shift.error
  change (signedPoly _ _).eval (parameters I 0) (parameters I 1) (parameters I 2) (parameters I 3) W +
    offset I reg a j * unit I.problem * (rowSign s * Shift.delta c r) ≤ _
  rw [eval,← Rat.mul_assoc _ (rowSign s),Rat.mul_comm _ (rowSign s),Rat.mul_assoc (rowSign s)]
  exact signed_drift s _ _ _ _ _ _ (nominal_drift z fine c hc nz r hr) (slots_error I H c hc r hr)

theorem Scene.all_exterior (fit : fits I reg a j) (fine : Precision I.problem p q L)
    (sufficient : protection (Padded.count I.problem) ≤ fractionBits (Padded.count I.problem) f + 150)
    (space : 2*Padded.count I.problem+1397 ≤ L) (same : z.Same) : z.Exterior := by
  have he : 0 ≤ ReliefSelection.eta (Padded.T I.problem) :=
    Rat.le_of_lt (eta_pos _ (LoadScale.positive _ _ _))
  have hw : WWindow (Padded.T I.problem) (3*ReliefSelection.nu) := by
    refine ⟨?_,Rat.le_refl⟩
    have hm := Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 256/1000000) he
    grind only
  exact z.exterior_of_drift fit fine sufficient space hw (drift z fine _) same

end
end Bridge.Forward
