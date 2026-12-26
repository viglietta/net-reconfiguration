import Bridge.EmitDrawCases
import ConvexUnfolding.Nets.Canonical.WMovingAxis

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI.PropW SectionJ.Canonical GuardErrors SingleCut
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

private theorem high (w : Fin 3 → Rat) : ∃ i, ∀ j, w j ≤ w i := by
  have two : ∃ i, w 0 ≤ w i ∧ w 1 ≤ w i := by
    by_cases h : w 0 ≤ w 1
    · exact ⟨1,h,Rat.le_refl⟩
    · exact ⟨0,Rat.le_refl,by grind only⟩
  obtain ⟨i,hi,hj⟩ := two
  by_cases h : w 2 ≤ w i
  · exact ⟨i,fun j => by rcases fin3_cases j with rfl|rfl|rfl <;> assumption⟩
  · exact ⟨2,fun j => by rcases fin3_cases j with rfl|rfl|rfl <;> grind only⟩

theorem nine {a b : Triangle Rat} (E : Point Rat)
    (all : ∀ i j, 0 < side E (corner a i) (corner b j)) : Drawing.Apart a b := by
  obtain ⟨i,left⟩ := high (fun r => det E (corner a r))
  obtain ⟨j,right⟩ := high (fun s => -det E (corner b s))
  let o := smul (1/2) (add (corner a i) (corner b j))
  have gap : det E (corner a i) < det E (corner b j) := by
    have := all i j
    unfold side det sub at this
    unfold det
    grind only
  have eq (x : Point Rat) :
      side E o x = det E x - (det E (corner a i)+det E (corner b j))/2 := by
    simp only [side,o,det,smul,add,sub]
    grind only
  refine ⟨E,o,?_,?_⟩
  · intro r
    rw [eq]
    have := left r
    grind only
  · intro s
    rw [eq]
    have := right s
    grind only

private theorem abs_det_bound (E r : Point Rat) {b : Rat} (h : n1 r ≤ b) :
    -(n1 E*b) ≤ det E r ∧ det E r ≤ n1 E*b := by
  have := Rat.le_trans (det_abs_le E r) (Rat.mul_le_mul_of_nonneg_left h (n1_nonneg E))
  have := le_abs (det E r)
  have := neg_abs_le (det E r)
  grind only

private theorem fixed_test {E x y a b u v : Point Rat} {t B : Rat}
    (pos : 0 < t) (small : t ≤ 1) (rad : 0 ≤ B)
    (hx : n1 (sub (sub x a) (smul t u)) ≤ t*t*B)
    (hy : n1 (sub (sub y b) (smul t v)) ≤ t*t*B)
    (hu : n1 u ≤ B) (hv : n1 v ≤ B)
    (h : 4*n1 E*t*B < side E a b ∨
      side E a b = 0 ∧ 2*n1 E*t*B < det E (sub v u)) :
    0 < side E x y := by
  have err := abs_det_bound E (sub (sub (sub y b) (smul t v))
    (sub (sub x a) (smul t u))) (show _ ≤ 2*(t*t*B) from
      Rat.le_trans (n1_sub_le _ _) (by grind only))
  have eq : det E (sub (sub (sub y b) (smul t v)) (sub (sub x a) (smul t u))) =
      side E x y - side E a b - t*det E (sub v u) := by
    simp only [side,det,sub,smul]
    grind only
  rw [eq] at err
  rcases h with h|⟨zero,gap⟩
  · have rate := abs_det_bound E (sub v u) (show _ ≤ 2*B from
      Rat.le_trans (n1_sub_le _ _) (by grind only))
    have := Rat.mul_le_mul_of_nonneg_left rate.1 (Rat.le_of_lt pos)
    have := Rat.mul_le_mul_of_nonneg_left small
      (Rat.mul_nonneg (Rat.mul_nonneg (n1_nonneg E) (Rat.le_of_lt pos)) rad)
    grind only
  · have := Rat.mul_lt_mul_of_pos_left gap pos
    grind only

namespace Scene
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask) {i j : Nat}
    (hi : i < M.faces.length) (hj : j < M.faces.length)

include hi hj

theorem fixed_axis (E : Point Rat)
    (all : ∀ r s, 4*n1 E*t k*z.B < side E (corner (z.reference i) r) (corner (z.reference j) s) ∨
      side E (corner (z.reference i) r) (corner (z.reference j) s) = 0 ∧
      2*n1 E*t k*z.B < det E (sub (z.speed j s) (z.speed i r))) :
    Drawing.Apart (z.actual i) (z.actual j) := by
  apply nine E
  intro r s
  exact fixed_test z.bound.pos z.small z.bound.rad (z.bound.near i hi r)
    (z.bound.near j hj s) (z.bound.speed i hi r) (z.bound.speed j hj s) (all r s)

theorem moving_edge (a b : Fin 3)
    (all : ∀ r s, CornerBounds.loss (t k) z.B < wMovingValue z.reference i j r s a b ∨
      wMovingValue z.reference i j r s a b = 0 ∧
      CornerBounds.loss (t k) z.B < wMovingDerivative z.reference z.speed i j r s a b) :
    Drawing.Apart (z.actual i) (z.actual j) := by
  apply nine (sub (corner (z.actual i) b) (corner (z.actual i) a))
  intro r s
  exact w_cort_moving _ _ _ _ _ _ (CornerBounds.uniform z.bound z.small)
    i j hi hj r s a b (all r s)

end Scene
end
end Bridge.Forward
