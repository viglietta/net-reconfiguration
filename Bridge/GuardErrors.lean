import Bridge.GuardRatio
import Bridge.HullTransfer
import ConvexUnfolding.Nets.TheoremT.ReferenceRadius

namespace Bridge.GuardErrors
open ConvexUnfolding BinaryTarget RationalArea TriangleSemantics PlaneRigidity
open SectionI SectionI.TheoremT SectionI.PropW SectionI.Val
open SectionC.DyadicBounds SectionC.CircuitBounds
open GuardBudget
noncomputable section
set_option maxHeartbeats 750000

def precision (F C A : Nat) := F + 44*C + A + 40

def Enough (F C A k d : Nat) :=
  bits (precision F C A) + bits (precision F C A) + d + 10 ≤ 2*k

def t (k : Nat) := Con.squeezeOf k * Con.squeezeOf k

def deviation (A k : Nat) := power A * (t k * t k)

theorem t_eq (k : Nat) : t k = radius (2*k) := squeeze_sq k

theorem t_pos (k : Nat) : 0 < t k := by rw [t_eq]; exact radius_pos _

theorem t_le (k : Nat) : t k ≤ 1 := by rw [t_eq]; exact radius_le_one _

structure Close (D : Data) (P Q : Nat → Q3) (C A k : Nat) : Prop where
  bits : ∀ i, i < (points D).length → PtBits (P i) C
  near : ∀ i, i < (points D).length → VBounded (sub3 (Q i) (P i)) (deviation A k)
  actual : ∀ i, i < (points D).length → pointAt (points D) i = scaleZ (Con.squeezeOf k) (Q i)

variable {D : Data} {P Q : Nat → Q3} {F C A k d : Nat}

theorem Close.hull (p : Close D P Q C A k) (ref : List Q3)
    (length : (points D).length = ref.length)
    (same : ∀ i, i < ref.length → P i = pointAt ref i) (enough : Enough F C A k d) :
    HullTransfer.Close ref (points D) C A k := by
  have scale : A + 14*C + 9 ≤ k := by unfold Enough GuardBudget.bits precision at enough; omega
  refine ⟨fun i hi => (same i hi) ▸ p.bits i (length.symm ▸ hi),length,scale,?_⟩
  intro i hi
  have lim : i < (points D).length := by rwa [length]
  rw [p.actual i lim,← same i hi]
  have h := p.near i lim
  have le : deviation A k ≤ HullTransfer.tolerance A k := by
    apply Rat.mul_le_mul_of_nonneg_left _ (power_nonneg _)
    have h1 := Rat.mul_le_mul_of_nonneg_left (t_le k) (Rat.le_of_lt (t_pos k))
    rwa [Rat.mul_one] at h1
  apply vbounded_mono _ le
  refine ⟨h.1,h.2.1,?_⟩
  have zz := h.2.2
  have s := squeezeOf_pos k
  have u : Con.squeezeOf k ≤ 1 := radius_le_one k
  change Bounded ((Q i).z - (P i).z) (deviation A k) at zz
  change Bounded (Con.squeezeOf k * (Q i).z - Con.squeezeOf k * (P i).z) _
  have h0 := Rat.le_of_lt s
  have err := Rat.mul_nonneg (power_nonneg A) (Rat.mul_nonneg (Rat.le_of_lt (t_pos k))
    (Rat.le_of_lt (t_pos k)))
  have bound := Rat.mul_le_mul_of_nonneg_right u err
  have l := Rat.mul_le_mul_of_nonneg_left zz.1 h0
  have r := Rat.mul_le_mul_of_nonneg_left zz.2 h0
  unfold deviation at *
  constructor <;> grind only

def ε (A k : Nat) := power (A+2) * (t k * t k)

theorem eps_eq (A k : Nat) : ε A k = 4 * deviation A k := by
  rw [ε,power_add,show power 2 = 4 by decide,deviation]
  grind only

theorem below (A k : Nat) : t k * t k ≤ ε A k := by
  have tt := Rat.mul_nonneg (Rat.le_of_lt (t_pos k)) (Rat.le_of_lt (t_pos k))
  have h := Rat.mul_le_mul_of_nonneg_right (power_one_le (A+2)) tt
  rw [Rat.one_mul] at h
  exact h

theorem small (enough : Enough F C A k d) :
    ε A k ≤ 1 ∧ 12*16*ε A k ≤ radius (4*(2*C)) := by
  have limit : A + 2 + 8 + 4*(2*C) ≤ 2*k := by unfold Enough bits precision at enough; omega
  have ht : t k ≤ radius (A+2+8+4*(2*C)) := by rw [t_eq]; exact radius_mono _ _ limit
  have h0 := Rat.le_of_lt (t_pos k)
  have h1 := Rat.mul_le_mul_of_nonneg_left (t_le k) h0
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (by simpa using h1) ht)
    (power_nonneg (A+2+8+4*(2*C)))
  rw [radius_power,power_add,power_add (A+2) 8,show power 8 = 256 by decide] at h2
  have eps0 := Rat.le_trans (Rat.mul_nonneg h0 h0) (below A k)
  have eps : ε A k * 256 * power (4*(2*C)) ≤ 1 := by unfold ε; grind only
  have ub := Rat.mul_le_mul_of_nonneg_right eps (radius_nonneg (4*(2*C)))
  rw [Rat.mul_assoc,power_radius,Rat.one_mul,Rat.mul_one] at ub
  have := radius_le_one (4*(2*C))
  change ε A k * 256 ≤ radius (4*(2*C)) at ub
  constructor <;> grind only

theorem grade (F C A k : Nat) :
    g3Const 16 (radius (4*(2*C))) (radius (6*(2*C))) * ε A k ≤
      power (precision F C A) * (t k * t k) := by
  have g := g3_16_le (2*C)
  rw [← power_add,← power_add,← power_add,← power_add] at g
  have e := Rat.mul_le_mul_of_nonneg_right g (power_nonneg (A+2))
  rw [← power_add] at e
  have up := Rat.le_trans e (power_mono _ (precision F C A) (by unfold precision; omega))
  rw [ε,← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right up (Rat.mul_nonneg (Rat.le_of_lt (t_pos k))
    (Rat.le_of_lt (t_pos k)))

def edge (u v : Q3) : Point Rat := (v.x-u.x,v.y-u.y)

theorem Close.edge_error (g : Close D P Q C A k) {i j : Nat}
    (hi : i < (points D).length) (hj : j < (points D).length) :
    n1 (sub (edge (Q i) (Q j)) (edge (P i) (P j))) ≤ ε A k ∧
    (((Q j).z-(Q i).z)-((P j).z-(P i).z)).abs ≤ ε A k := by
  have h := vbounded_sub (g.near j hj) (g.near i hi)
  have x := bounded_abs _ _ h.1
  have y := bounded_abs _ _ h.2.1
  have z := bounded_abs _ _ h.2.2
  have id (a b c d : Rat) : a-b-(c-d) = a-c-(b-d) := by grind only
  have eps0 := Rat.le_trans (Rat.mul_nonneg (Rat.le_of_lt (t_pos k)) (Rat.le_of_lt (t_pos k)))
    (below A k)
  rw [eps_eq] at eps0 ⊢
  simp only [n1,sub,edge,id (Q j).x (Q i).x,id (Q j).y (Q i).y,id (Q j).z (Q i).z]
  simp only [sub3] at x y z
  constructor <;> grind only

end
end Bridge.GuardErrors
