import Bridge.PlaneApart
import Bridge.CertifiedSolid

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.PropW SectionI.TheoremT SectionI.Val
open SectionC.DyadicBounds SectionC.CircuitBounds RationalArea
open RationalTreeDevelopment RationalDevelopmentCertificate
open SingleCut Chain.Cuts GuardErrors Lean.Grind
noncomputable section
set_option maxHeartbeats 650000
variable {C A k : Nat} {e : Rat}

structure Move (C : Nat) (e : Rat) (a u : Q3) : Prop where
  size : PtBits a C
  change : VBounded (sub3 u a) e

structure Safe (C : Nat) (e : Rat) : Prop where
  box : e ≤ power C
  limit : 336*e*power C*power C < 1/power (12*C)

theorem Safe.schedule (scale : A+14*C+9 ≤ k) : Safe C (HullTransfer.tolerance A k) := by
  obtain ⟨box,lim⟩ := HullTransfer.schedule A C k scale
  have cap := Rat.mul_le_mul_of_nonneg_right (squeezeOf_le_one k)
    (Rat.le_of_lt (inverse_positive _ (power_pos (12*C))))
  exact ⟨box,by grind only⟩

variable {a b c w u v y z : Q3}

theorem Move.box (h : Move C e a u) : VBounded a (power C) :=
  ⟨bounded_of_ratBits _ _ h.size.1,bounded_of_ratBits _ _ h.size.2.1,
    bounded_of_ratBits _ _ h.size.2.2⟩

theorem Move.planar (h : Move C e a u) (bits : 2 ≤ C) :
    Move C e ⟨a.x,a.y,0⟩ ⟨u.x,u.y,0⟩ := by
  have n := bounded_nonnegative _ _ h.change.1
  exact ⟨⟨h.size.1,h.size.2.1,Nat.le_trans (by decide +kernel : Con.ratBits 0 ≤ 2) bits⟩,
    h.change.1,h.change.2.1,by change Bounded (0-0) e; unfold Bounded; grind only⟩

theorem Safe.sign (p : Safe C e) (ha : Move C e a u) (hb : Move C e b v)
    (hc : Move C e c y) (hw : Move C e w z) (h : Val.orient a b c w ≠ 0) :
    (Val.orient a b c w < 0 → Val.orient u v y z < 0) ∧
    (0 < Val.orient a b c w → 0 < Val.orient u v y z) := by
  have ⟨lo,hi⟩ := orient_perturb _ _ _ _ _ _ _ _ _ _ ha.change hb.change hc.change hw.change
    ha.box hb.box hc.box hw.box p.box
  have gap := orient_gap _ _ _ _ _ ha.size hb.size hc.size hw.size h
  have l := p.limit
  have := inverse_positive _ (power_pos (12*C))
  grind only

theorem Safe.up (p : Safe C e) (bits : 2 ≤ C) (ha : Move C e a u) (hb : Move C e b v)
    (hc : Move C e c y) (h : 0 < Chain.Faces.orient a b c) :
    0 < (cross3 (sub3 v u) (sub3 y u)).z := by
  let o : Q3 := ⟨0,0,1⟩
  have l := bounded_nonnegative _ _ ha.change.1
  have fix : Move C e o o := by
    have i : Con.ratBits 0 ≤ C := Nat.le_trans (by decide +kernel : Con.ratBits 0 ≤ 2) bits
    exact ⟨⟨i,i,Nat.le_trans (by decide +kernel : Con.ratBits 1 ≤ 2) bits⟩,
      by simp only [VBounded,Bounded,o,sub3]; grind only⟩
  have top (x y z : Q3) : Val.orient ⟨x.x,x.y,0⟩ ⟨y.x,y.y,0⟩ ⟨z.x,z.y,0⟩ o =
      Chain.Faces.orient x y z := by
    simp only [Val.orient,det3,dot3,cross3,sub3,o,Chain.Faces.orient,ExtraAngle.det,
      ExtraAngle.sub,Chain.Faces.xy]
    grind only
  rw [← top] at h
  have a := (p.sign (ha.planar bits) (hb.planar bits) (hc.planar bits)
    fix (Rat.ne_of_gt h)).2 h
  rw [top u v y] at a
  exact a

theorem stable_pair {s t : Triangle Rat} {a b x y : Lift} (p : Safe C e) (bits : 2 ≤ C)
    (m : ∀ i, Move C e (a i) (x i)) (n : ∀ i, Move C e (b i) (y i))
    (s₁ : projected s x) (s₂ : projected t y)
    (oa : 0 < Chain.Faces.orient (a 0) (a 1) (a 2))
    (ob : 0 < Chain.Faces.orient (b 0) (b 1) (b 2))
    (fa : ∀ i, level a (b i) < 0) (fb : ∀ i, level b (a i) < 0) :
    Drawing.Apart s t := by
  refine plane_apart s₁ s₂ (p.up bits (m 0) (m 1) (m 2) oa)
    (p.up bits (n 0) (n 1) (n 2) ob) ?_ ?_
  · exact fun i => (p.sign (n 0) (n 1) (n 2) (m i) (Rat.ne_of_lt (fb i))).1 (fb i)
  · exact fun i => (p.sign (m 0) (m 1) (m 2) (n i) (Rat.ne_of_lt (fa i))).1 (fa i)
end
end Bridge.Forward
