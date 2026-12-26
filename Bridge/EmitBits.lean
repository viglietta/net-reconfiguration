import Bridge.EmitReference
import Bridge.HullTransfer
import ConvexUnfolding.Input.SpatialInputBounds
import ConvexUnfolding.Nets.Registered.CpCv

namespace Bridge.Emit
open Complexity ConvexUnfolding RationalArea SectionI Val
open SpatialInputBounds RationalHeight
open SectionI.Reg (ratWord)
open SectionI.Reg4 (ratWord_length)
open SectionI.Reg2 (natBits_length)

theorem ratBound (q : Rat) : Con.ratBits q ≤ (ratWord q).length := by
  rw [ratWord_length,natBits_length,natBits_length,Con.ratBits]
  omega

theorem pointBound (x : Q3) {C : Nat} (h : (pointWord x).length ≤ C) : PtBits x C := by
  rw [pointWord,pairWords_length,pairWords_length] at h
  have := ratBound x.x
  have := ratBound x.y
  have := ratBound x.z
  unfold PtBits
  omega

theorem memberBound {x : Q3} {xs : List Q3} (h : x ∈ xs) :
    (pointWord x).length ≤ (points xs).length := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change (pointWord x).length ≤ (pairWords (pointWord y) (points ys)).length
    rw [pairWords_length]
    rcases List.mem_cons.mp h with rfl|t
    · omega
    · have := ih t
      omega

theorem points_bits (xs : List Q3) : HullTransfer.Bits xs (points xs).length := by
  intro i hi
  apply pointBound
  apply memberBound
  rw [BinaryTarget.pointAt,List.getD,List.getElem?_eq_getElem hi]
  exact List.getElem_mem _

theorem height_of_bits {C : Nat} {q : Rat} (h : Con.ratBits q ≤ C) : Height C q := by
  rw [Con.ratBits,Nat.max_le] at h
  exact ⟨Nat.le_trans (Nat.le_of_lt (lt_two_pow_bitLength _))
    (Nat.pow_le_pow_right (by decide) h.1),
    Nat.le_trans (Nat.le_of_lt (lt_two_pow_bitLength _)) (Nat.pow_le_pow_right (by decide) h.2)⟩

theorem points_height (xs : List Q3) (i : Nat) (hi : i < xs.length) :
    Point3Height (points xs).length (BinaryTarget.pointAt xs i) := by
  have h := points_bits xs i hi
  exact ⟨height_of_bits h.1,height_of_bits h.2.1,height_of_bits h.2.2⟩

end Bridge.Emit
