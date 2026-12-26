import Bridge.ShiftBound
import Bridge.ShiftList

namespace Bridge.Shift
open ConvexUnfolding SectionI SectionI.PropW SectionJ.Canonical
open ConvexUnfolding.SectionC.DyadicBounds

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem active_count :
    (CanB.candFlat.map fun c => if c.2.2.1 = 0 then 0 else c.2.2.2.length).sum = 3094 := by
  decide +kernel

theorem all_contacts (c : ContactCode) (hc : c ∈ CanB.candFlat) :
    nominalContactCheck c = true ∧ (c.2.2.1 ≠ 0 → ∀ a ∈ c.2.2.2, test c a = true) := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
  have len : CanB.candFlat.length = 1853 := by decide +kernel
  have eq : candFlatF i = CanB.candFlat[i] := by
    rw [candFlatF_app,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    rfl
  have doneAll := checked (pass i (by omega))
  rw [eq] at doneAll
  exact doneAll

structure Comparison (actual : Rat) where
  c : ContactCode
  a : RowCode
  listed : c ∈ CanB.candFlat
  active : c.2.2.1 ≠ 0
  row : a ∈ c.2.2.2
  s : Bool
  sign : checkedSign (contactCoefficients nominalSlots c a) = some s
  h : Nat
  J : Nat
  T : Nat
  j : Rat
  W : Rat
  E : Rat
  n : Nat
  L : Nat
  hj : 1 ≤ J
  split : T = (64*h+1)*J
  load : j.abs ≤ (h:Rat)
  win : WWindow T W
  size : (T:Rat) ≤ power n
  precision : n+1397 ≤ L
  eps : E ≤ radius 600/(1000000*(T:Rat)*power L)
  drift : shifted (poly c a s) (rowSign s * delta c a) j W J T ≤ actual + error T E

theorem Comparison.margin {v : Rat} (z : Comparison v) :
    radius 1997/(2*((z.T:Rat)*z.T)) < v := by
  obtain ⟨s,sign,k,low,good⟩ := test_sound ((all_contacts z.c z.listed).2 z.active z.a z.row)
  have e := Option.some.inj (sign.symm.trans z.sign)
  subst s
  exact robust z.hj z.split z.load z.win z.size z.precision z.eps k low good z.drift

theorem Comparison.pos {v : Rat} (z : Comparison v) : 0 < v := by
  have p : 0 < z.T := z.split.symm ▸ Nat.mul_pos (by omega) z.hj
  have ht := Rat.natCast_pos.mpr p
  have inv := SectionC.CircuitBounds.inverse_positive _ (Rat.mul_pos (show (0:Rat) < 2 by decide)
    (Rat.mul_pos ht ht))
  have m := z.margin
  have lo : 0 < radius 1997/(2*((z.T:Rat)*z.T)) := by
    simpa only [Rat.div_def,Rat.one_mul] using Rat.mul_pos (radius_pos 1997) inv
  grind only

end Bridge.Shift
