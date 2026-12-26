import Bridge.Reserve
import ConvexUnfolding.Nets.Heights.WordPrograms
import ConvexUnfolding.Formula.CNSEncoding
import ConvexUnfolding.Nets.TheoremT.S6
import ConvexUnfolding.Nets.Tables.H1GuardHeight

namespace Bridge.Disk
open ConvexUnfolding
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionJ.Registered

noncomputable section

def ruler := BinarySource.encode ⟨0,[]⟩

private theorem delta_positive (J L H N T : Nat) (hn : 1 ≤ N) (ht : 1 ≤ T) :
    0 < Fib.FwdD.deltaRef J L H N T := by
  have n : (0 : Rat) < N := by exact_mod_cast (show 0 < N from hn)
  have t : (0 : Rat) < T := by exact_mod_cast (show 0 < T from ht)
  have large := inverse_positive _ (Rat.mul_pos (power_pos (1834+2*L))
    (Rat.mul_pos (Rat.mul_pos n n) (Rat.mul_pos t t)))
  have small := inverse_positive _ (power_pos (J+H+1854))
  unfold Fib.FwdD.deltaRef
  grind

theorem side_positive : 0 < SectionJ.TheoremT.sideGap ruler := by
  have read : BinarySource.parse ruler = some ⟨0,[]⟩ :=
    BinarySource.parse_encode _ (by intro c hc; cases hc)
  have hn : 1 ≤ srcN ruler := by
    rw [srcN_of_parse read]
    exact SectionH.CountingExterior.ExteriorCount.nSrc_pos _ _ read
  exact delta_positive _ _ _ _ _ hn (ReliefSelection.Programs.srcT_pos read)

private theorem lower {q : Rat} (h : 0 < q) : radius (reciprocalExponent q) ≤ q := by
  have h0 := radius_pos (reciprocalExponent q)
  rcases reciprocal_lower_bound q (by grind only) with pos|neg
  · exact pos
  · grind only

def sideBits := reciprocalExponent (SectionJ.TheoremT.sideGap ruler)

theorem enough_side {d : Nat} (hd : sideBits ≤ d) : radius d ≤ SectionJ.TheoremT.sideGap ruler :=
  Rat.le_trans (radius_mono sideBits d hd) (lower side_positive)

theorem enough_row (j n d : Nat) (t : Nat → Rat) (T : Nat)
    (ht : t 3 = 1/(T:Rat)) (pos : 1 ≤ T) (hi : (T:Rat) ≤ power n)
    (digits : n+n+2036 ≤ d) :
    let r := (h1GuardSign j : Rat)*h1GuardRho j t
    radius d ≤ r*r/power 436 := by
  intro r
  have good : (0 : Rat) < T := by exact_mod_cast (show 0 < T from pos)
  have bound := amplitude n (h1GuardPower j) good hi (by unfold h1GuardPower; split <;> decide)
  apply Rat.le_trans (radius_mono _ _ digits)
  apply square_reserve
  have nonneg : 0 ≤ 1/(T:Rat)/power (h1GuardPower j) := Rat.le_trans (radius_nonneg _) bound
  dsimp only [r,h1GuardRho]
  rw [ht]
  unfold h1GuardSign
  split
  · simpa only [Rat.intCast_one,Rat.one_mul,Rat.abs_of_nonneg nonneg] using bound
  · simp only [Rat.intCast_neg,Rat.intCast_one,Rat.neg_mul,Rat.one_mul,Rat.abs_neg,
      Rat.abs_of_nonneg nonneg]
    exact bound

end
end Bridge.Disk
