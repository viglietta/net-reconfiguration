import Bridge.ExtraAngle

namespace Bridge.ExtraAngle
set_option maxHeartbeats 420000

structure Margins (r d : Rat) (Y : Vec) : Prop where
  s1t1 : dot clockwise Y < -d/64 ∧ det clockwise Y < -d/64 ∧ det clockwise (below d) < -d/64 ∧
    d/64 < det clockwise (right r) ∧ d/64 < det clockwise (above d)
  s2t1 : dot (right r) Y < -d/64 ∧ det (right r) (below d) < -d/64 ∧
    d/64 < det (right r) (above d)
  bothT2 : dot (diagonal r) Y < -d/64 ∧ det (diagonal r) Y < -d/64 ∧
    det (diagonal r) (below d) < -d/64 ∧ det (diagonal r) (right r) < -d/64 ∧
    d/64 < det (diagonal r) (above d) ∧ d/64 < det (diagonal r) (left r)
  s2t3 : d/64 < dot between Y ∧ d/64 < det between (below d) ∧
    d/64 < det between (right r) ∧ det between (left r) < -d/64 ∧ det between Y < -d/64

theorem margins (r d v : Rat) (hd : 0 < d) (tiny : d ≤ 1/128)
    (lo : -1/128 ≤ r) (hi : r ≤ 1/128) (a : 3*d/8 < v) (b : v < 5*d/8) :
    Margins r d (-d/8,-v) := by
  have hn := Rat.le_of_lt hd
  have hv : 0 ≤ v := by grind
  have rv := Rat.mul_le_mul_of_nonneg_right lo hv
  have vr := Rat.mul_le_mul_of_nonneg_right hi hv
  have rd := Rat.mul_le_mul_of_nonneg_right lo hn
  have dr := Rat.mul_le_mul_of_nonneg_right hi hn
  have maxsq := Rat.mul_nonneg (show 0 ≤ 1/128-r by grind) (show 0 ≤ 1/128+r by grind)
  have rr : 0 ≤ r*r := by
    rcases (Rat.le_total : 0 ≤ r ∨ r ≤ 0) with h | h
    · exact Rat.mul_nonneg h h
    · have nn : 0 ≤ -r := by grind
      have := Rat.mul_nonneg nn nn
      grind
  constructor <;>
    simp only [dot,det,clockwise,diagonal,between,right,left,above,below,add,J] <;>
    grind

def flip (up : Bool) (z : Vec) := if up then z else (z.1,-z.2)
def dir (up : Bool) (z : Vec) := if up then z else (-z.1,z.2)

theorem local_margins (x z : Rat) (up : Bool) (hz : 0 < z) (hx : z < x)
    (hc : x ≤ 1/128) :
    let d := x-z
    let r := if up then -x else z
    let a := column (if up then x else z)
    Margins r d (flip up (sub (extra x z) a)) := by
  have hd : 0 < x-z := by grind
  have small : x-z ≤ 1/128 := by grind
  obtain ⟨⟨xlo,xhi⟩,⟨zlo,zhi⟩⟩ := vertical x z (1/128) hz hx hc
  have h := (projection x z).1
  cases up with
  | false =>
    have eq : flip false (sub (extra x z) (column z)) =
        (-(x-z)/8,-((extra x z).2-z)) := by
      simp only [flip,sub,column,Bool.false_eq_true,↓reduceIte,h,Prod.mk.injEq]; grind
    change Margins z _ (flip false (sub (extra x z) (column z)))
    rw [eq]
    apply margins _ _ _ hd small <;> grind
  | true =>
    have eq : flip true (sub (extra x z) (column x)) =
        (-(x-z)/8,-(x-(extra x z).2)) := by
      simp only [flip,sub,column,↓reduceIte,h,Prod.mk.injEq]; grind
    change Margins (-x) _ (flip true (sub (extra x z) (column x)))
    rw [eq]
    apply margins _ _ _ hd small <;> grind

end Bridge.ExtraAngle
