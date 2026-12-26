import Std

namespace Bridge.ExtraAngle

abbrev Vec := Rat × Rat
def sub (p q : Vec) : Vec := (p.1-q.1, p.2-q.2)
def dot (p q : Vec) : Rat := p.1*q.1 + p.2*q.2
def det (p q : Vec) : Rat := p.1*q.2 - p.2*q.1
def J (p : Vec) : Vec := (-p.2, p.1)
def add (p q : Vec) : Vec := (p.1+q.1, p.2+q.2)
def scale (k : Rat) (p : Vec) : Vec := (k*p.1, k*p.2)

def L : Vec := (0,0)
def R : Vec := (1,0)
def column (x : Rat) : Vec := (1/2,x)

def alpha (x z : Rat) : Rat := (x-z)/4
def beta (x z : Rat) : Rat := (1-alpha x z)/2
def extra (x z : Rat) : Vec :=
  add (scale (alpha x z) L) (add (scale (beta x z) (column x)) (scale (beta x z) (column z)))

theorem projection (x z : Rat) :
    (extra x z).1 = 1/2 - (x-z)/8 ∧
    (extra x z).2 = (1-(x-z)/4)*(x+z)/2 := by
  simp only [extra, add, scale, alpha, beta, column, L]
  constructor <;> grind

theorem barycentric (x z c : Rat) (hz : 0 < z) (hx : z < x)
    (hc : x ≤ c) (tiny : c ≤ 1/128) :
    0 < alpha x z ∧ 0 < beta x z ∧ alpha x z + beta x z + beta x z = 1 := by
  unfold beta alpha
  grind

theorem vertical (x z c : Rat) (hz : 0 < z) (hx : z < x) (hc : x ≤ c) :
    let d := x-z
    let y := (extra x z).2
    (d/2-c*d/4 ≤ x-y ∧ x-y ≤ d/2+c*d/4) ∧
    (d/2-c*d/4 ≤ y-z ∧ y-z ≤ d/2+c*d/4) := by
  rw [(projection x z).2]
  have hd : 0 ≤ x-z := by grind
  have hi := Rat.mul_le_mul_of_nonneg_left (show x+z ≤ 2*c by grind) hd
  have lo := Rat.mul_nonneg hd (show 0 ≤ x+z by grind)
  grind

def frame (x z : Rat) (upper : Bool) (p : Vec) : Vec :=
  if upper then (p.1-1/2, p.2-x) else (p.1-1/2, z-p.2)

def right (r : Rat) : Vec := (1/2,r)
def left (r : Rat) : Vec := (-1/2,r)
def below (d : Rat) : Vec := (0,-d)
def above (k : Rat) : Vec := (0,k)

def clockwise : Vec := (1,-1/16)
def diagonal (r : Rat) : Vec := add (right r) (J (right r))
def between : Vec := (-1/8,-1)

structure Signs (r d k : Rat) (Y : Vec) : Prop where
  s1t1 : dot clockwise Y < 0 ∧ det clockwise Y < 0 ∧ det clockwise (below d) < 0 ∧
    0 < det clockwise (right r) ∧ 0 < det clockwise (above k)
  s2t1 : dot (right r) Y < -d/20 ∧ det (right r) (below d) < 0 ∧
    0 < det (right r) (above k)
  bothT2 : dot (diagonal r) Y < 0 ∧ det (diagonal r) Y < 0 ∧
    det (diagonal r) (below d) < 0 ∧ det (diagonal r) (right r) < 0 ∧
    0 < det (diagonal r) (above k) ∧ 0 < det (diagonal r) (left r)
  s2t3 : 0 < dot between Y ∧ 0 < det between (below d) ∧
    0 < det between (right r) ∧ det between (left r) < 0 ∧ det between Y < 0

private theorem square (r : Rat) : 0 ≤ r*r := by
  rcases (Rat.le_total : 0 ≤ r ∨ r ≤ 0) with h | h
  · exact Rat.mul_nonneg h h
  · have nn : 0 ≤ -r := by grind
    have := Rat.mul_nonneg nn nn
    grind

theorem axes (r d k v : Rat) (hd : 0 < d) (hk : 0 < k)
    (lo : -1/128 ≤ r) (hi : r ≤ 1/128) (a : 3*d/8 < v) (b : v < 5*d/8) :
    Signs r d k (-d/8,-v) := by
  have hn := Rat.le_of_lt hd
  have hv : 0 ≤ v := by grind
  have rv := Rat.mul_le_mul_of_nonneg_right lo hv
  have vr := Rat.mul_le_mul_of_nonneg_right hi hv
  have rd := Rat.mul_le_mul_of_nonneg_right lo hn
  have dr := Rat.mul_le_mul_of_nonneg_right hi hn
  have rk := Rat.mul_le_mul_of_nonneg_right hi (Rat.le_of_lt hk)
  have rr := square r
  have maxsq := Rat.mul_nonneg (show 0 ≤ 1/128-r by grind) (show 0 ≤ 1/128+r by grind)
  constructor <;>
    simp only [dot, det, clockwise, diagonal, between, right, left, above, below, add, J] <;>
    grind

theorem opening (x z c k : Rat) (upper : Bool) (hz : 0 < z) (hx : z < x)
    (hc : x ≤ c) (tiny : c ≤ 1/128) (hk : 0 < k) :
    let d := x-z
    let r := if upper then -x else z
    let f := frame x z upper
    let b := if upper then z else x
    f L = left r ∧ f R = right r ∧ f (column b) = below d ∧
      Signs r d k (f (extra x z)) := by
  have hd : 0 < x-z := by grind
  have hi := Rat.mul_le_mul_of_nonneg_right tiny (Rat.le_of_lt hd)
  obtain ⟨⟨xlo,xhi⟩,⟨zlo,zhi⟩⟩ := vertical x z c hz hx hc
  have h := (projection x z).1
  cases upper with
  | false =>
    have eq : frame x z false (extra x z) = (-(x-z)/8,-((extra x z).2-z)) := by
      simp only [frame, Bool.false_eq_true, ↓reduceIte, h, Prod.mk.injEq]
      grind
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [frame,L,left]; grind
    · simp [frame,R,right]; grind
    · simp [frame,column,below]; grind
    · rw [eq]
      apply axes _ _ _ _ hd hk <;> grind
  | true =>
    have eq : frame x z true (extra x z) = (-(x-z)/8,-(x-(extra x z).2)) := by
      simp only [frame, ↓reduceIte, h, Prod.mk.injEq]
      grind
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [frame,L,left]; grind
    · simp [frame,R,right]; grind
    · simp [frame,column,below]; grind
    · rw [eq]
      apply axes _ _ _ _ hd hk <;> grind

theorem center_small :
    let δ : Rat := 1 / 2^120
    δ * (1+δ) / (1+2*δ) ≤ 1/128 := by decide +kernel

theorem obtuse (x z c : Rat) (hz : 0 < z) (hx : z < x)
    (hc : x ≤ c) (tiny : c ≤ 1/128) :
    dot (sub R (column x)) (sub (extra x z) (column x)) < -(x-z)/20 ∧
    dot (sub R (column z)) (sub (extra x z) (column z)) < -(x-z)/20 := by
  have top := (opening x z c 1 true hz hx hc tiny (by decide)).2.2.2.s2t1.1
  have bot := (opening x z c 1 false hz hx hc tiny (by decide)).2.2.2.s2t1.1
  simp only [R, column, sub, dot, frame, right, Bool.false_eq_true, ↓reduceIte] at top bot ⊢
  grind

theorem transverse (q Y : Vec) (κ : Rat) :
    det q (scale κ (J Y)) = κ * dot q Y := by
  simp only [det, dot, scale, J]
  grind

theorem motion {r d k κ : Rat} {Y : Vec} (signs : Signs r d k Y) (hd : 0 < d)
    (hκ : 0 < κ) :
    let jump := scale κ (J Y)
    det clockwise jump < 0 ∧ det (right r) jump < 0 ∧
      det (diagonal r) jump < 0 ∧ 0 < det between jump := by
  have neg (q : Vec) (hq : dot q Y < 0) : det q (scale κ (J Y)) < 0 := by
    rw [transverse]
    have := Rat.mul_pos hκ (show 0 < -(dot q Y) by grind)
    grind
  exact ⟨neg _ signs.s1t1.1, neg (right r) (by have := signs.s2t1.1; grind),
    neg _ signs.bothT2.1, by rw [transverse]; exact Rat.mul_pos hκ signs.s2t3.1⟩

theorem other_end {r d k κa κy : Rat} {Y : Vec} (signs : Signs r d k Y)
    (hd : 0 < d) (ha : 0 < κa) (hy : 0 < κy) :
    let e := right r
    let back := sub (0,0) e
    let toY := sub Y e
    let jump := add (scale κa (J back)) (scale κy (J toY))
    0 < det back (sub (below d) e) ∧ det e jump < 0 := by
  have obt := signs.s2t1.1
  have rr := square r
  have negA : dot (right r) (sub (0,0) (right r)) < 0 := by
    simp only [dot, sub, right]
    grind
  have negY : dot (right r) (sub Y (right r)) < 0 := by
    simp only [dot, sub, right] at obt ⊢
    grind
  have a := Rat.mul_pos ha (show 0 < -dot (right r) (sub (0,0) (right r)) by grind)
  have y := Rat.mul_pos hy (show 0 < -dot (right r) (sub Y (right r)) by grind)
  simp only [dot, det, right, below, add, scale, sub, J] at a y ⊢
  grind

end Bridge.ExtraAngle
