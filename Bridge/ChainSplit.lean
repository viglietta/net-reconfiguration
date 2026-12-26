import Bridge.ExtraAngle
import ConvexUnfolding.Polyhedron.Source.SourceRounding

namespace Bridge.Chain.Split
open Bridge.ExtraAngle
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.SourceRounding
open Lean.Grind

def denom (x z : Rat) := (x-z)*alpha x z*beta x z*beta x z
def charge (x z ρ : Rat) := ρ*ρ/denom x z
def lGrad (x z ρ : Rat) : Vec := (-2*(ρ/alpha x z),0)
def xGrad (x z ρ : Rat) : Vec := scale (ρ/((x-z)*beta x z)) (-2*z,1)
def zGrad (x z ρ : Rat) : Vec := scale (ρ/((x-z)*beta x z)) (2*x,-1)
def lTerm (x z ρ : Rat) (p : Vec) := dot (lGrad x z ρ) p + ρ/alpha x z
def xTerm (x z ρ : Rat) (p : Vec) := dot (xGrad x z ρ) p
def zTerm (x z ρ : Rat) (p : Vec) := dot (zGrad x z ρ) p

variable {x z ρ : Rat}

theorem planes (gap : x-z ≠ 0) (al : alpha x z ≠ 0) (be : beta x z ≠ 0) :
    lTerm x z ρ (column x) = 0 ∧ lTerm x z ρ (column z) = 0 ∧
    xTerm x z ρ L = 0 ∧ xTerm x z ρ (column z) = 0 ∧
    zTerm x z ρ L = 0 ∧ zTerm x z ρ (column x) = 0 ∧
    lTerm x z ρ (extra x z) = ρ ∧ xTerm x z ρ (extra x z) = ρ ∧
    zTerm x z ρ (extra x z) = ρ := by
  have eq : alpha x z + 2*beta x z = 1 := by unfold beta; grind
  have e1 := Rat.div_mul_cancel (a := ρ) al
  have nz : (x-z)*beta x z ≠ 0 := by grind
  have e2 := Rat.div_mul_cancel (a := ρ) nz
  simp only [lTerm,xTerm,zTerm,lGrad,xGrad,zGrad,extra,dot,L,column,add,scale]
  grind only

def area (g h k : Vec) := det (sub h g) (sub k g)/2

theorem loss (gap : x-z ≠ 0) (al : alpha x z ≠ 0) (be : beta x z ≠ 0)
    (g : Vec) (ρ : Rat) :
    let a := add g (lGrad x z ρ)
    let b := add g (zGrad x z ρ)
    let c := add g (xGrad x z ρ)
    let K := charge x z ρ
    area g a b = beta x z*K ∧ area g c a = beta x z*K ∧
    area g b c = alpha x z*K ∧ area a b c = K := by
  have eq : alpha x z + 2*beta x z = 1 := by unfold beta; grind
  have nz : (x-z)*beta x z ≠ 0 := by grind
  have nz' : denom x z ≠ 0 := by unfold denom; grind
  have e1 := Rat.div_mul_cancel (a := ρ) al
  have e2 := Rat.div_mul_cancel (a := ρ) nz
  have e3 : charge x z ρ * denom x z = ρ*ρ := Rat.div_mul_cancel nz'
  have p : (ρ/alpha x z)*(ρ/((x-z)*beta x z)) = beta x z*charge x z ρ := by
    unfold denom at e3
    grind
  have q : (ρ/((x-z)*beta x z))*(ρ/((x-z)*beta x z))*(x-z) =
      alpha x z*charge x z ρ := by
    unfold denom at e3
    grind
  simp only [area,lGrad,xGrad,zGrad,sub,det,add,scale]
  grind only

theorem balance (x z K : Rat) :
    K - (beta x z*K + beta x z*K) = alpha x z*K ∧
    scale K (extra x z) =
      add (scale (beta x z*K) (column x)) (scale (beta x z*K) (column z)) := by
  have eq : alpha x z + 2*beta x z = 1 := by unfold beta; grind
  simp only [extra,add,scale,L,column,Prod.mk.injEq]
  grind only

theorem denominator (pos : 0 < x-z) (small : x-z ≤ 1/4) :
    0 < alpha x z ∧ 15/32 ≤ beta x z ∧ beta x z ≤ 1/2 ∧
    (x-z)*(x-z)/20 ≤ denom x z ∧ denom x z ≤ 1/4 := by
  have b : 15/32 ≤ beta x z ∧ beta x z ≤ 1/2 := by unfold beta alpha; grind
  have b0 : 0 ≤ beta x z := by grind
  have lo := Rat.mul_le_mul_of_nonneg_right b.1 b0
  have low : 1/5 ≤ beta x z*beta x z := by grind
  have upper := Rat.mul_le_mul_of_nonneg_right b.2 b0
  have up : beta x z * beta x z ≤ 1/4 := by grind
  have d2 := Rat.mul_pos pos pos
  have low' := Rat.mul_le_mul_of_nonneg_left low (Rat.le_of_lt d2)
  have high' := Rat.mul_le_mul_of_nonneg_left up (Rat.le_of_lt d2)
  have ds := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt pos)
  refine ⟨by unfold alpha; grind,b.1,b.2,?_⟩
  unfold denom alpha
  grind

def lift (x z Y : Rat) (p : Nat) := floorSqrt (denom x z*Y) (3*p)

private theorem small_error {q : Rat} (p : Nat) (lo : 0 ≤ q) (hi : q ≤ 1/4) :
    0 ≤ q-floorSqrt q p*floorSqrt q p ∧
    q-floorSqrt q p*floorSqrt q p < 2*radius p := by
  obtain ⟨nonneg,low,up⟩ := floorSqrt_bounds q p lo
  have h : floorSqrt q p ≤ 1/2 := by
    apply Classical.byContradiction
    intro bad
    have a := Rat.mul_lt_mul_of_pos_right (show 1/2 < floorSqrt q p by grind)
      (show 0 < floorSqrt q p by grind)
    grind
  have hp := radius_pos p
  have h1 := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
  have h2 := Rat.mul_le_mul_of_nonneg_right (radius_le_one p) (Rat.le_of_lt hp)
  change q < (floorSqrt q p+radius p)*(floorSqrt q p+radius p) at up
  grind

private theorem cube (p : Nat) : radius (3*p) = radius p*radius p*radius p := by
  rw [show 3*p=p+p+p by omega]
  simp only [radius,power_add,Rat.div_def,Rat.inv_mul_rev,Rat.one_mul]
  grind only

theorem rounded {Y : Rat} {p : Nat} (dy : x-z = radius p)
    (tiny : radius p ≤ 1/4) (lower : 40*radius p < Y) (upper : Y ≤ 1) :
    let ρ := lift x z Y p
    let K := charge x z ρ
    0 < ρ ∧ 0 < K ∧ K ≤ Y ∧ Y-40*radius p < K ∧
    0 ≤ Y/2-beta x z*K ∧ Y/2-beta x z*K < 21*radius p := by
  intro ρ K
  have rp := radius_pos p
  have rr := Rat.mul_pos rp rp
  obtain ⟨_,bl,bu,dlo,dhi⟩ := denominator (x:=x) (z:=z) (by grind only) (by grind only)
  rw [dy] at dlo
  have pos : 0 < denom x z := by grind
  have lo : 0 ≤ denom x z*Y := Rat.mul_nonneg (Rat.le_of_lt pos) (by grind only)
  have hi : denom x z*Y ≤ 1/4 := by
    have := Rat.mul_le_mul_of_nonneg_left upper (Rat.le_of_lt pos)
    grind only
  have a : 0 ≤ ρ := (floorSqrt_bounds _ _ lo).1
  have err : 0 ≤ denom x z*Y - ρ*ρ ∧ denom x z*Y - ρ*ρ < 2*radius (3*p) :=
    small_error _ lo hi
  rw [cube p] at err
  have exactK : K*denom x z = ρ*ρ := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have a1 : K ≤ Y := by apply Rat.le_of_mul_le_mul_right _ pos; grind only
  have a2 : Y-40*radius p < K := by
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt pos)
    have := Rat.mul_le_mul_of_nonneg_left dlo (Rat.le_of_lt rp)
    grind
  have a3 : 0 < K := by grind only
  have a4 : 0 < ρ := by
    apply Classical.byContradiction
    intro bad
    have zero : ρ = 0 := by grind only
    rw [zero,Rat.zero_mul] at exactK
    have := Rat.mul_pos a3 pos
    grind only
  have rem := Rat.mul_le_mul_of_nonneg_left (show K ≤ 1 by grind only) (Rat.le_of_lt rp)
  have rem0 := Rat.mul_pos rp a3
  have b : beta x z = (1-radius p/4)/2 := by unfold beta alpha; rw [dy]
  refine ⟨a4,a3,a1,a2,?_⟩
  rw [b]
  grind

end Bridge.Chain.Split
