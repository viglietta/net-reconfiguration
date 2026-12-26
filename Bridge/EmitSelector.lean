import Bridge.EmitCompensate
import ConvexUnfolding.Nets.TheoremT.ActualSourceRows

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
open SectionC.CircuitBounds SectionC.DyadicBounds

theorem selector (fine : Precision I.problem p q L) (δ : Rat) :
    let s := charged reg a j 0 p q
    let t := charged reg a j 1 p q
    let u := firstMoment reg a j 0 p q
    let v := firstMoment reg a j 1 p q
    ∃ m, ∀ i, i < 1797 → ∀ l : Fin 3,
      sourceValue CanB.footP (height I H) 1 CanB.e0 (s-δ) (s+t)
        (sub2 u (scale2 δ centerPoint)) (add2 u v) i l.val = clean z.localSpeed m δ i l := by
  intro s t u v
  obtain ⟨m,hm⟩ := clean_ports z fine δ
  refine ⟨m,?_⟩
  intro i hi l
  exact sourceValue_eq_corners_of_ports _ _ _ _ canonical_footprint CanB.decode_e0 _
    (clean_strain z fine m δ) (clean_coherent z m δ) _ _ _ _ hm i hi l
    (decoded_selector_coverage _ _ _ (by decide) _ CanB.decode_e0 _ hi)

private theorem translate (s δ E : Rat) (u O : Q2) (e : 0 ≤ E)
    (h : Box (sub2 u (scale2 s O)) (E/8)) :
    Box (sub2 (sub2 u (scale2 δ O)) (scale2 (s-δ) O)) (E/4) := by
  unfold Box Bounded sub2 scale2 at *
  grind only

theorem compensated (fine : Precision I.problem p q L) :
    let δ := offset I reg a j * unit I.problem
    ∃ m, ∀ i, i < 1797 → ∀ l : Fin 3,
      Box (sub2 (clean z.localSpeed m δ i l)
        (nominalValue CanB.footP (height I H) nuC circumC 1 CanB.e0 i l.val))
          (31 * error I.problem L) := by
  intro δ
  obtain ⟨m,hm⟩ := selector z fine δ
  refine ⟨m,?_⟩
  intro i hi l
  rw [← hm i hi l]
  have he : 0 ≤ error I.problem L :=
    Rat.mul_nonneg (by have := unit_pos I.problem; grind only) (radius_nonneg L)
  have b := charges reg a j fine
  have u := translate _ δ _ _ _ he (moment_at reg a j fine 0)
  have v := combined_moment reg a j fine
  have c : circumC = centerPoint := by decide +kernel
  have r : nuC = radius 600 := by decide +kernel
  rw [← c] at u
  dsimp only at v b
  rw [← c] at v
  rw [← r] at b
  exact sourceValue_error8 _ _ _ _ canonical_footprint _ _ _ _ _ _ _ _ he b.1 b.2 u v hi l.isLt

end
end Bridge.Forward
