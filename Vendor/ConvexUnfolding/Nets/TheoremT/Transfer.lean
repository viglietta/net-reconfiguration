module

public import ConvexUnfolding.Nets.TheoremT.Statement

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T: Lemma T2 (determinant transfer) and Corollary T (sign transfer)

Module `ConvexUnfolding.Nets.TheoremT.Transfer`, namespace `ConvexUnfolding.SectionI.TheoremT`.

Setting: a (normalised) development `X` of a tree, its flat layout `Lay`, and a corner-value field `V`.
The **corner expansion** hypothesis `CornerExp X Lay V t E f` says that every corner of face `f` satisfies
`n1 (X_f(P) − P − t·V_f(P)) ≤ E`. (Module `ConvexUnfolding.Nets.TheoremT.Corners` derives it from shape-ratio expansions.)

Proved (over `ℚ`):

* `carry_exp`: carried points inherit the expansion with error `bmass w · E`;
* **`transfer_T`** (FHT Lemma T2 / first inequality of Theorem T, exact rational form): for points
  `a, b` carried by `f` and `c` carried by `g` (barycentric `ℓ¹` mass `≤ Bw`), with
  `n1 (b − a) ≤ A0`, `n1 (U(b) − U(a)) ≤ A1`, `n1 (c − a) ≤ B0`, `n1 (U(c) − U(a)) ≤ B1`,
  `|D(X) − D0 − t·D1| ≤ t² A1 B1 + (A0 + t A1)·2BwE + 2BwE·(B0 + t B1 + 2BwE)`;
* `transfer_T0`: the second inequality `|D(X) − D0| ≤ t (A1 B0 + A0 B1) + remainder`;
* `radius_bounds`: the four `n1` bounds from a radius `R` of the layout corners and a bound `Vb` on the
  corner values (`A0, B0 ≤ 2 Bw R`, `A1, B1 ≤ 2 Bw Vb`);
* **`corT_i`, `corT_ii`** (Corollary T): (i) `|D − D0| ≤ C < |D0|` ⇒ `D` has the sign of `D0`;
  (ii) `D0 = 0`, `|D − D0 − t D1| ≤ Γ t`, `Γ < |D1|`, `t > 0` ⇒ `D` has the sign of `D1`;
* `D_simil`: `D` scales by `sq c` under the similarity `p ↦ d + c·(p − o)` (`cmul`), so signs of `D`
  computed in W's normalised frame are the signs in the candidate frame.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionI.PropW

/-- Corner expansion of face `f` with error `E`. -/
def CornerExp (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (t E : Rat) (f : Nat) : Prop :=
  ∀ k : Fin 3, n1 (sub (sub (corner (X f) k) (corner (Lay f) k)) (smul t (V f k))) ≤ E

/-- The remainder of a carried point. -/
def carryErr (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (t : Rat) (f : Nat)
    (w : Rat × Rat × Rat) : Point Rat :=
  sub (sub (carry (X f) w) (carry (Lay f) w)) (smul t (carry (cornerTri V f) w))

theorem n1_three (a b c : Rat) (u v x : Point Rat) :
    n1 (add (add (smul a u) (smul b v)) (smul c x)) ≤ a.abs*n1 u+b.abs*n1 v+c.abs*n1 x := by
  have h1 := n1_add_le (add (smul a u) (smul b v)) (smul c x)
  have h2 := n1_add_le (smul a u) (smul b v)
  have h3 := n1_smul_le a u; have h4 := n1_smul_le b v; have h5 := n1_smul_le c x
  grind

theorem carry_exp (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (t E : Rat) (f : Nat)
    (h : CornerExp X Lay V t E f) (w : Rat × Rat × Rat) :
    n1 (carryErr X Lay V t f w) ≤ bmass w*E := by
  have e : carryErr X Lay V t f w=
      add (add (smul w.1 (sub (sub (corner (X f) 0) (corner (Lay f) 0)) (smul t (V f 0))))
        (smul w.2.1 (sub (sub (corner (X f) 1) (corner (Lay f) 1)) (smul t (V f 1)))))
        (smul w.2.2 (sub (sub (corner (X f) 2) (corner (Lay f) 2)) (smul t (V f 2)))) := by
    unfold carryErr carry combination cornerTri
    show _=add (add (smul w.1 (sub (sub (X f).a (Lay f).a) (smul t (V f 0))))
        (smul w.2.1 (sub (sub (X f).b (Lay f).b) (smul t (V f 1)))))
        (smul w.2.2 (sub (sub (X f).c (Lay f).c) (smul t (V f 2))))
    unfold add sub smul
    apply Prod.ext <;> simp only [] <;> grind
  rw [e]
  have k := n1_three w.1 w.2.1 w.2.2 (sub (sub (corner (X f) 0) (corner (Lay f) 0)) (smul t (V f 0)))
    (sub (sub (corner (X f) 1) (corner (Lay f) 1)) (smul t (V f 1)))
    (sub (sub (corner (X f) 2) (corner (Lay f) 2)) (smul t (V f 2)))
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have a0 := abs_nonneg' w.1; have a1 := abs_nonneg' w.2.1; have a2 := abs_nonneg' w.2.2
  have m0 := Rat.mul_le_mul_of_nonneg_left h0 a0
  have m1 := Rat.mul_le_mul_of_nonneg_left h1 a1
  have m2 := Rat.mul_le_mul_of_nonneg_left h2 a2
  unfold bmass
  grind

/-- **Lemma T2 / Theorem T, first inequality (exact rational form).** -/
theorem transfer_T (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (t E Bw A0 A1 B0 B1 : Rat)
    (f g : Nat) (wa wb wc : Rat × Rat × Rat) (ht : 0 ≤ t)
    (hf : CornerExp X Lay V t E f) (hg : CornerExp X Lay V t E g)
    (hma : bmass wa ≤ Bw) (hmb : bmass wb ≤ Bw) (hmc : bmass wc ≤ Bw) (hE : 0 ≤ E)
    (hA0 : n1 (sub (carry (Lay f) wb) (carry (Lay f) wa)) ≤ A0)
    (hA1 : n1 (sub (carry (cornerTri V f) wb) (carry (cornerTri V f) wa)) ≤ A1)
    (hB0 : n1 (sub (carry (Lay g) wc) (carry (Lay f) wa)) ≤ B0)
    (hB1 : n1 (sub (carry (cornerTri V g) wc) (carry (cornerTri V f) wa)) ≤ B1) :
    (Dval X f g wa wb wc-Dval Lay f g wa wb wc-t*D1val Lay V f g wa wb wc).abs ≤
      t*t*A1*B1+(A0+t*A1)*(2*Bw*E)+(2*Bw*E)*(B0+t*B1+2*Bw*E) := by
  have ea := carry_exp X Lay V t E f hf wa
  have eb := carry_exp X Lay V t E f hf wb
  have ec := carry_exp X Lay V t E g hg wc
  have hrE : n1 (sub (carryErr X Lay V t f wb) (carryErr X Lay V t f wa)) ≤ 2*Bw*E := by
    have := n1_sub_le (carryErr X Lay V t f wb) (carryErr X Lay V t f wa)
    have := Rat.mul_le_mul_of_nonneg_right hma hE
    have := Rat.mul_le_mul_of_nonneg_right hmb hE
    grind
  have hrW : n1 (sub (carryErr X Lay V t g wc) (carryErr X Lay V t f wa)) ≤ 2*Bw*E := by
    have := n1_sub_le (carryErr X Lay V t g wc) (carryErr X Lay V t f wa)
    have := Rat.mul_le_mul_of_nonneg_right hma hE
    have := Rat.mul_le_mul_of_nonneg_right hmc hE
    grind
  have hD : Dval X f g wa wb wc=
      det (add (add (sub (carry (Lay f) wb) (carry (Lay f) wa))
          (smul t (sub (carry (cornerTri V f) wb) (carry (cornerTri V f) wa))))
          (sub (carryErr X Lay V t f wb) (carryErr X Lay V t f wa)))
        (add (add (sub (carry (Lay g) wc) (carry (Lay f) wa))
          (smul t (sub (carry (cornerTri V g) wc) (carry (cornerTri V f) wa))))
          (sub (carryErr X Lay V t g wc) (carryErr X Lay V t f wa))) := by
    unfold Dval carryErr
    congr 1 <;> (unfold add sub smul; apply Prod.ext <;> simp only [] <;> grind)
  rw [hD]
  exact det_expansion _ _ _ _ _ _ t A0 A1 (2*Bw*E) B0 B1 (2*Bw*E) ht hA0 hA1 hrE hB0 hB1 hrW

/-- **Theorem T, second inequality.** -/
theorem transfer_T0 (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (t E Bw A0 A1 B0 B1 : Rat)
    (f g : Nat) (wa wb wc : Rat × Rat × Rat) (ht : 0 ≤ t)
    (hf : CornerExp X Lay V t E f) (hg : CornerExp X Lay V t E g)
    (hma : bmass wa ≤ Bw) (hmb : bmass wb ≤ Bw) (hmc : bmass wc ≤ Bw) (hE : 0 ≤ E)
    (hA0 : n1 (sub (carry (Lay f) wb) (carry (Lay f) wa)) ≤ A0)
    (hA1 : n1 (sub (carry (cornerTri V f) wb) (carry (cornerTri V f) wa)) ≤ A1)
    (hB0 : n1 (sub (carry (Lay g) wc) (carry (Lay f) wa)) ≤ B0)
    (hB1 : n1 (sub (carry (cornerTri V g) wc) (carry (cornerTri V f) wa)) ≤ B1) :
    (Dval X f g wa wb wc-Dval Lay f g wa wb wc).abs ≤
      t*(A1*B0+A0*B1)+(t*t*A1*B1+(A0+t*A1)*(2*Bw*E)+(2*Bw*E)*(B0+t*B1+2*Bw*E)) := by
  have h := transfer_T X Lay V t E Bw A0 A1 B0 B1 f g wa wb wc ht hf hg hma hmb hmc hE hA0 hA1 hB0 hB1
  have hd1 : (D1val Lay V f g wa wb wc).abs ≤ A1*B0+A0*B1 := by
    unfold D1val
    have k := abs_add_le (det (sub (carry (cornerTri V f) wb) (carry (cornerTri V f) wa))
      (sub (carry (Lay g) wc) (carry (Lay f) wa)))
      (det (sub (carry (Lay f) wb) (carry (Lay f) wa)) (sub (carry (cornerTri V g) wc) (carry (cornerTri V f) wa)))
    have k1 := det_abs_le (sub (carry (cornerTri V f) wb) (carry (cornerTri V f) wa))
      (sub (carry (Lay g) wc) (carry (Lay f) wa))
    have k2 := det_abs_le (sub (carry (Lay f) wb) (carry (Lay f) wa))
      (sub (carry (cornerTri V g) wc) (carry (cornerTri V f) wa))
    have hA1' : 0 ≤ A1 := Rat.le_trans (n1_nonneg _) hA1
    have hA0' : 0 ≤ A0 := Rat.le_trans (n1_nonneg _) hA0
    have m1 := Rat.mul_le_mul_of_nonneg_right hA1 (n1_nonneg (sub (carry (Lay g) wc) (carry (Lay f) wa)))
    have m2 := Rat.mul_le_mul_of_nonneg_left hB0 hA1'
    have m3 := Rat.mul_le_mul_of_nonneg_right hA0 (n1_nonneg (sub (carry (cornerTri V g) wc) (carry (cornerTri V f) wa)))
    have m4 := Rat.mul_le_mul_of_nonneg_left hB1 hA0'
    grind
  have k := abs_add_le (Dval X f g wa wb wc-Dval Lay f g wa wb wc-t*D1val Lay V f g wa wb wc)
    (t*D1val Lay V f g wa wb wc)
  have k2 := abs_mul_le t (D1val Lay V f g wa wb wc)
  rw [Rat.abs_of_nonneg ht] at k2
  have k3 := Rat.mul_le_mul_of_nonneg_left hd1 ht
  have e : Dval X f g wa wb wc-Dval Lay f g wa wb wc-t*D1val Lay V f g wa wb wc+t*D1val Lay V f g wa wb wc=
      Dval X f g wa wb wc-Dval Lay f g wa wb wc := by grind
  rw [e] at k
  grind

theorem n1_carry_le (t : Triangle Rat) (w : Rat × Rat × Rat) (R : Rat)
    (ha : n1 t.a ≤ R) (hb : n1 t.b ≤ R) (hc : n1 t.c ≤ R) : n1 (carry t w) ≤ bmass w*R := by
  have e : carry t w=add (add (smul w.1 t.a) (smul w.2.1 t.b)) (smul w.2.2 t.c) := by
    unfold carry combination add smul; rfl
  rw [e]
  have k := n1_three w.1 w.2.1 w.2.2 t.a t.b t.c
  have m0 := Rat.mul_le_mul_of_nonneg_left ha (abs_nonneg' w.1)
  have m1 := Rat.mul_le_mul_of_nonneg_left hb (abs_nonneg' w.2.1)
  have m2 := Rat.mul_le_mul_of_nonneg_left hc (abs_nonneg' w.2.2)
  unfold bmass; grind

/-- The four `n1` bounds of `transfer_T` from a radius bound. -/
theorem radius_bounds (s u : Triangle Rat) (w w' : Rat × Rat × Rat) (R Bw : Rat)
    (hs : n1 s.a ≤ R ∧ n1 s.b ≤ R ∧ n1 s.c ≤ R) (hu : n1 u.a ≤ R ∧ n1 u.b ≤ R ∧ n1 u.c ≤ R)
    (hw : bmass w ≤ Bw) (hw' : bmass w' ≤ Bw) (hR : 0 ≤ R) :
    n1 (sub (carry s w) (carry u w')) ≤ 2*Bw*R := by
  have h1 := n1_carry_le s w R hs.1 hs.2.1 hs.2.2
  have h2 := n1_carry_le u w' R hu.1 hu.2.1 hu.2.2
  have h3 := n1_sub_le (carry s w) (carry u w')
  have m1 := Rat.mul_le_mul_of_nonneg_right hw hR
  have m2 := Rat.mul_le_mul_of_nonneg_right hw' hR
  grind

/-! ### Corollary T -/

/-- **Corollary T (i).** -/
theorem corT_i (D D0 C : Rat) (h : (D-D0).abs ≤ C) (hgap : C<D0.abs) :
    (0<D0 → 0<D) ∧ (D0<0 → D<0) := by
  have h1 := le_abs (D-D0); have h2 := neg_abs_le (D-D0)
  constructor
  · intro hp; rw [Rat.abs_of_nonneg (Rat.le_of_lt hp)] at hgap; grind
  · intro hn
    have : D0.abs=-D0 := by rw [← Rat.abs_neg]; exact Rat.abs_of_nonneg (by grind)
    rw [this] at hgap; grind

/-- **Corollary T (ii).** -/
theorem corT_ii (D D0 D1 t Γ : Rat) (ht : 0<t) (hD0 : D0=0) (h : (D-D0-t*D1).abs ≤ Γ*t)
    (hrow : Γ<D1.abs) : (0<D1 → 0<D) ∧ (D1<0 → D<0) := by
  subst hD0
  have h1 := le_abs (D-0-t*D1); have h2 := neg_abs_le (D-0-t*D1)
  constructor
  · intro hp
    rw [Rat.abs_of_nonneg (Rat.le_of_lt hp)] at hrow
    have : Γ*t<D1*t := Rat.mul_lt_mul_of_pos_right hrow ht
    grind
  · intro hn
    have e : D1.abs=-D1 := by rw [← Rat.abs_neg]; exact Rat.abs_of_nonneg (by grind)
    rw [e] at hrow
    have : Γ*t<(-D1)*t := Rat.mul_lt_mul_of_pos_right hrow ht
    grind

/-- Determinants scale by `sq c` under a direct similarity `p ↦ d + c·(p − o)`. -/
theorem D_simil (c o d : Point Rat) (x y z : Point Rat) :
    det (sub (add d (cmul c (sub y o))) (add d (cmul c (sub x o))))
        (sub (add d (cmul c (sub z o))) (add d (cmul c (sub x o)))) =
      sq c*det (sub y x) (sub z x) := by
  unfold det sub add cmul hinge sq dot; simp only []; grind

end ConvexUnfolding.SectionI.TheoremT
