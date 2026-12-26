import ConvexUnfolding.Nets.TheoremT.ConBody
import ConvexUnfolding.Polyhedron.DyadicBounds

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.CornerBounds
open ConvexUnfolding TriangleSemantics PlaneRigidity RationalTreeDevelopment
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW

structure Bounds (F : Nat) (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (t E R V : Rat) : Prop where
  pos : 0 < t
  err : 0 ≤ E
  rad : 0 ≤ R
  vel : 0 ≤ V
  near : ∀ f, f < F → CornerExp X L U t E f
  here : ∀ f, f < F → ∀ k, n1 (corner (L f) k) ≤ R
  speed : ∀ f, f < F → ∀ k, n1 (U f k) ≤ V

def remainder (t E R V : Rat) :=
  remT t E 4 (2*4*R) (2*4*V) (2*4*R) (2*4*V)

def constant (t E R V : Rat) :=
  t * ((2*4*V)*(2*4*R)+(2*4*R)*(2*4*V)) + remainder t E R V

theorem signs {F : Nat} {X L : Nat → Triangle Rat} {U : Nat → Fin 3 → Point Rat}
    {t E R V Γ : Rat} (a : Bounds F X L U t E R V)
    (small : remainder t E R V ≤ Γ*t) :
    CorTF F X L U (AdmW 4) (constant t E R V) Γ := by
  have rad (f : Nat) (hf : f < F) :
      n1 (L f).a ≤ R ∧ n1 (L f).b ≤ R ∧ n1 (L f).c ≤ R :=
    ⟨a.here f hf 0,a.here f hf 1,a.here f hf 2⟩
  have vel (f : Nat) (hf : f < F) :
      n1 (cornerTri U f).a ≤ V ∧ n1 (cornerTri U f).b ≤ V ∧ n1 (cornerTri U f).c ≤ V :=
    ⟨a.speed f hf 0,a.speed f hf 1,a.speed f hf 2⟩
  constructor
  · intro f g wa wb wc hf hg ha hb hc h
    have bound : (Dval X f g wa wb wc - Dval L f g wa wb wc).abs ≤ constant t E R V :=
      transfer_T0 X L U t E 4 _ _ _ _ f g wa wb wc (Rat.le_of_lt a.pos)
        (a.near f hf) (a.near g hg) ha.2 hb.2 hc.2 a.err
        (radius_bounds _ _ wb wa R 4 (rad f hf) (rad f hf) hb.2 ha.2 a.rad)
        (radius_bounds _ _ wb wa V 4 (vel f hf) (vel f hf) hb.2 ha.2 a.vel)
        (radius_bounds _ _ wc wa R 4 (rad g hg) (rad f hf) hc.2 ha.2 a.rad)
        (radius_bounds _ _ wc wa V 4 (vel g hg) (vel f hf) hc.2 ha.2 a.vel)
    have neg := neg_abs_le (Dval X f g wa wb wc - Dval L f g wa wb wc)
    grind only
  · intro f g wa wb wc hf hg ha hb hc tie h
    have bound : (Dval X f g wa wb wc - Dval L f g wa wb wc -
        t*D1val L U f g wa wb wc).abs ≤ remainder t E R V :=
      transfer_T X L U t E 4 _ _ _ _ f g wa wb wc (Rat.le_of_lt a.pos)
        (a.near f hf) (a.near g hg) ha.2 hb.2 hc.2 a.err
        (radius_bounds _ _ wb wa R 4 (rad f hf) (rad f hf) hb.2 ha.2 a.rad)
        (radius_bounds _ _ wb wa V 4 (vel f hf) (vel f hf) hb.2 ha.2 a.vel)
        (radius_bounds _ _ wc wa R 4 (rad g hg) (rad f hf) hc.2 ha.2 a.rad)
        (radius_bounds _ _ wc wa V 4 (vel g hg) (vel f hf) hc.2 ha.2 a.vel)
    have neg := neg_abs_le (Dval X f g wa wb wc - Dval L f g wa wb wc -
        t*D1val L U f g wa wb wc)
    have lt := Rat.mul_lt_mul_of_pos_right h a.pos
    grind only

def loss (t B : Rat) : Rat := 512*t*B*B

theorem uniform {F : Nat} {X L : Nat → Triangle Rat} {U : Nat → Fin 3 → Point Rat}
    {t B : Rat} (a : Bounds F X L U t (t*t*B) B B) (tiny : t ≤ 1) :
    CorTF F X L U (AdmW 4) (loss t B) (loss t B) := by
  have t0 := Rat.le_of_lt a.pos
  have sq := Rat.mul_nonneg t0 t0
  have sq1 := Rat.mul_le_mul_of_nonneg_left tiny t0
  have b2 := Rat.mul_nonneg a.rad a.rad
  have k2 := Rat.mul_nonneg sq b2
  have k3 := Rat.mul_le_mul_of_nonneg_right tiny k2
  have k4 := Rat.mul_le_mul_of_nonneg_right (show t*t ≤ 1 by grind only) k2
  have rem : remainder t (t*t*B) B B ≤ 384*t*t*B*B := by
    unfold remainder remT
    grind only
  have small : remainder t (t*t*B) B B ≤ loss t B*t := by
    unfold loss
    grind only
  have hc : constant t (t*t*B) B B ≤ loss t B := by
    have := Rat.mul_le_mul_of_nonneg_right sq1 b2
    unfold constant loss
    grind only
  obtain ⟨zero,first⟩ := signs a small
  exact ⟨fun f g x y z hf hg hx hy hz more =>
    zero f g x y z hf hg hx hy hz (by grind only),first⟩

open ConvexUnfolding.SectionC.DyadicBounds

theorem precision (b d : Nat) {B t : Rat} (hb : 0 ≤ B) (size : B ≤ power b)
    (htiny : t ≤ radius (b+b+d+10)) : loss t B < radius d := by
  have upper := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right htiny hb) hb
  have all := Rat.mul_le_mul_of_nonneg_left
    (show B*B ≤ power b*power b from Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_right size hb)
      (Rat.mul_le_mul_of_nonneg_left size (power_nonneg b))) (radius_nonneg (b+b+d+10))
  have eq := radius_power (b+b+d+10)
  rw [power_add (b+b+d) 10,power_add (b+b) d,power_add b b,
      show power 10 = 1024 by decide] at eq
  have val := radius_power d
  unfold loss
  apply Classical.byContradiction
  intro no
  have down := Rat.mul_le_mul_of_nonneg_right (show radius d ≤ 512*t*B*B by grind only)
    (power_nonneg d)
  have up := Rat.mul_le_mul_of_nonneg_right upper (power_nonneg d)
  have top := Rat.mul_le_mul_of_nonneg_right all (power_nonneg d)
  grind only

end Bridge.CornerBounds
