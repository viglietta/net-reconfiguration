import Bridge.ShiftMeaning
import Bridge.NominalReserve

namespace Bridge.Shift
open ConvexUnfolding SectionI SectionI.PropW SectionI.ReliefSelection SectionJ.Canonical
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

def shifted (R : RowPoly) (D j W : Rat) (J T : Nat) :=
  R.eval (Baseline.coord 0 J T) (Baseline.coord 1 J T) (Baseline.coord 2 J T)
    (1/(T:Rat)) W + j*(nu/(T:Rat))*D

def error (T : Nat) (E : Rat) := 7*radius 40000/((T:Rat)*T) + 1984*E

theorem robust {R : RowPoly} {D j W E actual : Rat} {h J T n L : Nat}
    (hj : 1 ≤ J) (split : T = (64*h+1)*J) (load : j.abs ≤ (h:Rat))
    (win : WWindow T W) (size : (T:Rat) ≤ power n) (precision : n+1397 ≤ L)
    (eps : E ≤ radius 600/(1000000*(T:Rat)*power L))
    (pos : 0 ≤ R.K) (low : 1/power 1391 ≤ R.mLo) (good : Dichotomy R D)
    (drift : shifted R D j W J T ≤ actual + error T E) :
    radius 1997/(2*((T:Rat)*T)) < actual := by
  have big : (h:Rat)+1 ≤ T := by
    have hh : h+1 ≤ T := by
      have := Nat.mul_le_mul_left (64*h+1) hj
      omega
    exact_mod_cast hh
  have v : 0 ≤ nu := radius_nonneg 600
  have reserve := NominalReserve.actual R hj split win pos low
  refine CrossMargin.positive (K := R.K) (D := D) (B₀ := R.b0) (B₁ := R.b1) (B₂ := R.b2)
    v load big good size precision eps (Rat.le_refl) ?_
  unfold shifted error at drift
  unfold CrossMargin.shift
  grind only

end
end Bridge.Shift
