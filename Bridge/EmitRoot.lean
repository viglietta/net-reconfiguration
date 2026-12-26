import Bridge.EmitRatSum

namespace Bridge.Emit.Q
open Complexity ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionE.RegisteredPairMaps
open SectionE.SignedRationalNormalization (encode)
open SectionI.Reg (ratWord natBits_value)
open SectionI.ReliefSelection.Programs (isqrtW isqrtW_value isqrtW_polyTime sqrt_unique)

def candidate (w : Word) := div (cast (isqrtW (num w))) (cast (isqrtW (den w)))

theorem candidate_poly : PolyTime candidate :=
  div_poly (polyTime_comp (g:=cast) cast_poly (polyTime_comp (g:=isqrtW) isqrtW_polyTime num_poly))
    (polyTime_comp (g:=cast) cast_poly (polyTime_comp (g:=isqrtW) isqrtW_polyTime den_poly))

def exactRoot (w : Word) :=
  if mul (candidate w) (candidate w) = w then candidate w else ratWord 0

theorem exactRoot_poly : PolyTime exactRoot := by
  refine polyTime_congr (fun w => ?_) (cond_poly (eq_poly (mul_poly candidate_poly candidate_poly)
    polyTime_id) candidate_poly (const_poly (ratWord 0)))
  simp [exactRoot]

private theorem square (m : Nat) : Nat.sqrt (m^2) = m := by
  rw [Nat.pow_two]
  exact (sqrt_unique m (m*m) (Nat.le_refl _) (by rw [Nat.succ_mul,Nat.mul_succ]; omega)).symm

theorem candidate_spec (a : Rat) (ha : 0 ≤ a) :
    candidate (ratWord (a*a)) = ratWord a := by
  have s : a*a = a^2 := by grind
  have hn : (a.num.natAbs : Int) = a.num := by
    have := Rat.num_nonneg.mpr ha
    omega
  rw [candidate,cast_spec,cast_spec,isqrtW_value,isqrtW_value,div_spec,s]
  have m : value (num (ratWord (a^2))) = a.num.natAbs^2 := by
    rw [num,ratWord,encode,secondWord_pair,firstWord_pair,natBits_value,Rat.num_pow,Int.natAbs_pow]
  have d : value (den (ratWord (a^2))) = a.den^2 := by
    rw [den,ratWord,encode,secondWord_pair,secondWord_pair,natBits_value,Rat.den_pow]
  rw [m,d,square,square,← Rat.intCast_natCast a.num.natAbs,hn,← Rat.mkRat_eq_div,Rat.mkRat_self]

theorem exactRoot_spec (a : Rat) (ha : 0 ≤ a) :
    exactRoot (ratWord (a*a)) = ratWord a := by
  rw [exactRoot,candidate_spec a ha,mul_spec,ite_eq_left rfl]

theorem fallback (w : Word) (bad : ∀ a : Rat, ratWord (a*a) ≠ w) :
    exactRoot w = ratWord 0 := by
  rw [exactRoot,ite_eq_right]
  simp only [candidate,cast_spec,div_spec,mul_spec]
  exact bad _

end Bridge.Emit.Q
