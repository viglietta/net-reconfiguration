import Bridge.EmitAxes

namespace Bridge.Forward.Scene
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI.PropW SectionC.DyadicBounds GuardErrors
open SingleCut Chain Chain.Cuts Chain.Patch ColumnFaces
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 12000
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

theorem one : 1 ≤ z.B := by
  let g : Bridge.Column.Triangle := (1,2,3)
  let h := fixedHeights (Padded.count I.problem) H I
  let i := addr D M mask g
  have hg : g ∈ faces (Sequence.flags I.problem) := by simp [faces,g]
  obtain ⟨hi,_,_⟩ := Registered.source reg z.route g hg
  obtain ⟨j,lab⟩ := Registered.represented reg z.route g hg 0
  rw [Registered.label_exact_id reg.mesh z.route _ hi] at lab
  have first : GuardTree.flat D M mask (points I.problem p q h) i j =
      (sketch I.problem p q g).a := by
    change GuardTransfer.xy (points I.problem p q h) (labs D M mask i j) = _
    rw [show labs D M mask i j = ids g 0 from lab]
    exact inside I.problem p q h ((face_iff _ _).mp hg) 0
  have r := z.frame.bound.here i hi j
  rw [z.frame.exact_corner _ hg j,first] at r
  change n1 (Faces.xy (Chain.Patch.vertex I.problem p q 1)) ≤ _ at r
  rw [Chain.Patch.right] at r
  exact Rat.le_trans (by decide +kernel) r

theorem static_cost (E : Point Rat) (norm : n1 E ≤ 128) :
    4*n1 E*t k*z.B ≤ CornerBounds.loss (t k) z.B := by
  have tb := Rat.mul_nonneg (Rat.le_of_lt (t_pos k)) z.bound.rad
  have := Rat.mul_le_mul_of_nonneg_right norm tb
  have := Rat.mul_le_mul_of_nonneg_right z.one tb
  unfold CornerBounds.loss
  grind only

theorem tie_cost (E : Point Rat) (norm : n1 E ≤ 128) :
    2*n1 E*t k*z.B ≤ CornerBounds.loss (t k) z.B := by
  have tb := Rat.mul_nonneg (Rat.le_of_lt (t_pos k)) z.bound.rad
  have := Rat.mul_nonneg (n1_nonneg E) tb
  have := z.static_cost E norm
  grind only

theorem reserve (m : Nat) (hm : m ≤ fractionBits (Padded.count I.problem) f + 150) :
    CornerBounds.loss (t k) z.B < radius m := by
  have := z.prec
  have := radius_mono _ _ hm
  grind only

end
end Bridge.Forward.Scene
