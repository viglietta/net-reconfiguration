module

public import ConvexUnfolding.Nets.PropW.Statement

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, G3: the per-face shape-ratio expansion, square-root free

Module `ConvexUnfolding.Nets.PropW.FaceAlgebra`, namespace `ConvexUnfolding.SectionI.PropW`.

Proved (over `ℚ`, no square roots, no analysis):

* `ex_div`: quotient expansion. If `X' = X + t X₁ + r_X`, `Y' = Y + t Y₁ + r_Y` with `|r_X| ≤ c e`,
  `|r_Y| ≤ d e`, `0 < y0 ≤ Y`, `Y₁ ≥ 0`, `t² ≤ e`, `2 d e ≤ y0`, then
  `|X'/Y' − X/Y − t (X₁Y − XY₁)/Y²| ≤ divConst c d mX mX1 mY mY1 (1/y0) · e`;
* `ex_root`: positive-root expansion without square roots. If `δ ≥ 0`, `δ² = D² + tQ + r_Q`, `0 < Dmin ≤ D`,
  then `|δ − D − tQ/(2D)| ≤ (cQ/Dmin + mQ(mQ + cQ)/(2 Dmin³)) e` (via `δ − D = (δ² − D²)/(δ + D)`);
* `rem_S`, `rem_A`, `rem_Q`: the remainders of `|u'|²`, `u'·v'` and `|u'×v'|²` for `u' = (U, sα)`,
  `v' = (V, sβ)`, `t = s²`, against the footprint data `(u, v, a, b)`;
* **`face_ratio_expansion : FaceAlgebraStatement`** (G3a): `n1 (z' − z − t z₁) ≤ g3Const P Smin Dmin · e`;
* **`mul_form`** (G3b): `w' = w + t w₁ + r`, `w ≠ 0` ⇒ `w' = w (1 + t w₁/w + r/w)` with
  `n1 (r/w) ≤ n1 r · n1 w / |w|²`; this is the shape `w' = w (1 + tζ + ρ)` of W's `hinge_taylor`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity

theorem abs_le_iff' (x M : Rat) : x.abs ≤ M ↔ -M ≤ x ∧ x ≤ M := by
  constructor
  · intro h; have := le_abs x; have := neg_abs_le x; grind
  · intro h; exact abs_le_of x M h.1 h.2

theorem abs_mul_nonneg_right (x w : Rat) (hw : 0 ≤ w) : (x*w).abs = x.abs*w := by
  rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with hx | hx
  · rw [Rat.abs_of_nonneg hx, Rat.abs_of_nonneg (Rat.mul_nonneg hx hw)]
  · have h1 : 0 ≤ -x := by grind
    have h2 : 0 ≤ -(x*w) := by have := Rat.mul_nonneg h1 hw; grind
    rw [Rat.abs_of_nonpos hx, Rat.abs_of_nonpos (by grind)]
    grind

theorem mul_le_mul4 (a b c d : Rat) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    a*c ≤ b*d := by
  have h1 := Rat.mul_le_mul_of_nonneg_right hab hc
  have h2 := Rat.mul_le_mul_of_nonneg_left hcd (show 0 ≤ b by grind)
  grind

theorem abs_mul_le_of (x y mx my : Rat) (hx : x.abs ≤ mx) (hy : y.abs ≤ my) : (x*y).abs ≤ mx*my := by
  have := abs_mul_le x y
  have := mul_le_mul4 x.abs mx y.abs my (abs_nonneg' x) hx (abs_nonneg' y) hy
  grind

theorem inv_pos_of (y iy : Rat) (hy : 0 < y) (h : y*iy = 1) : 0 < iy := by
  rcases (Rat.le_total : iy ≤ 0 ∨ 0 ≤ iy) with h1 | h1
  · have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hy)
    grind
  · rcases Rat.le_iff_lt_or_eq.mp h1 with h2 | h2
    · exact h2
    · subst h2; grind

/-- `1/Y ≤ 1/y0` for `0 < y0 ≤ Y`, in inverse form. -/
theorem inv_le_inv' (y0 Y iy iY : Rat) (hy0 : 0 < y0) (hY : y0 ≤ Y) (hiy : y0*iy = 1) (hiY : Y*iY = 1) :
    iY ≤ iy := by
  have hiy0 := inv_pos_of y0 iy hy0 hiy
  have hiY0 := inv_pos_of Y iY (by grind) hiY
  have h := Rat.mul_le_mul_of_nonneg_left hY (Rat.le_of_lt (Rat.mul_pos hiy0 hiY0))
  have e1 : iy*iY*y0 = iY := by grind
  have e2 : iy*iY*Y = iy := by grind
  rw [e1, e2] at h
  exact h

/-- Numerator bound of the quotient expansion. -/
theorem ex_div_num (t e X Y Y1 rX rY K c d mX mY1 KK : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htt : t*t ≤ e) (hY : 0 ≤ Y) (hY1 : 0 ≤ Y1) (hY1m : Y1 ≤ mY1)
    (hX : X.abs ≤ mX) (hK : K.abs ≤ KK) (hrX : rX.abs ≤ c*e) (hrY : rY.abs ≤ d*e) :
    (rX*(Y*Y)-X*Y*rY-t*t*K*Y1-t*K*rY).abs ≤ e*(c*(Y*Y)+mX*Y*d+KK*mY1+KK*d) := by
  have a1 := abs_sub_le (rX*(Y*Y)-X*Y*rY-t*t*K*Y1) (t*K*rY)
  have a2 := abs_sub_le (rX*(Y*Y)-X*Y*rY) (t*t*K*Y1)
  have a3 := abs_sub_le (rX*(Y*Y)) (X*Y*rY)
  have b1 : (rX*(Y*Y)).abs ≤ c*e*(Y*Y) := by
    rw [abs_mul_nonneg_right _ _ (Rat.mul_nonneg hY hY)]
    exact Rat.mul_le_mul_of_nonneg_right hrX (Rat.mul_nonneg hY hY)
  have b2 : (X*Y*rY).abs ≤ mX*Y*(d*e) := by
    have : X*Y*rY = (X*rY)*Y := by grind
    rw [this, abs_mul_nonneg_right _ _ hY]
    have := abs_mul_le_of X rY mX (d*e) hX hrY
    have := Rat.mul_le_mul_of_nonneg_right this hY
    grind
  have b3 : (t*t*K*Y1).abs ≤ e*KK*mY1 := by
    have htt' : (t*t).abs ≤ e := by rw [Rat.abs_of_nonneg (Rat.mul_nonneg ht0 ht0)]; exact htt
    have hY1' : Y1.abs ≤ mY1 := by rw [Rat.abs_of_nonneg hY1]; exact hY1m
    have := abs_mul_le_of (t*t*K) Y1 (e*KK) mY1 (abs_mul_le_of (t*t) K e KK htt' hK) hY1'
    exact this
  have b4 : (t*K*rY).abs ≤ 1*KK*(d*e) := by
    have ht' : t.abs ≤ 1 := by rw [Rat.abs_of_nonneg ht0]; exact ht1
    exact abs_mul_le_of (t*K) rY (1*KK) (d*e) (abs_mul_le_of t K 1 KK ht' hK) hrY
  grind

/-- Quotient expansion: `X'/Y' − X/Y − t (X₁Y − XY₁)/Y²` is second order. -/
theorem ex_div (t e X X' X1 Y Y' Y1 c d mX mX1 mY mY1 y0 iy : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htt : t*t ≤ e) (he0 : 0 ≤ e)
    (hy0 : 0 < y0) (hiy : y0*iy = 1) (hY : y0 ≤ Y) (hYm : Y ≤ mY) (hY1 : 0 ≤ Y1) (hY1m : Y1 ≤ mY1)
    (hX : X.abs ≤ mX) (hX1 : X1.abs ≤ mX1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hrX : (X'-X-t*X1).abs ≤ c*e) (hrY : (Y'-Y-t*Y1).abs ≤ d*e) (hsmall : 2*(d*e) ≤ y0) :
    (X'/Y'-X/Y-t*((X1*Y-X*Y1)/(Y*Y))).abs ≤ divConst c d mX mX1 mY mY1 iy*e := by
  generalize hrXd : X'-X-t*X1 = rX at hrX
  generalize hrYd : Y'-Y-t*Y1 = rY at hrY
  have hX' : X' = X+t*X1+rX := by grind
  have hY' : Y' = Y+t*Y1+rY := by grind
  subst hX'
  clear hrXd
  have hYpos : 0 < Y := by grind
  have hrY2 := (abs_le_iff' rY (d*e)).mp hrY
  have htY1 : 0 ≤ t*Y1 := Rat.mul_nonneg ht0 hY1
  have hY'lo : Y/2 ≤ Y' := by grind
  have hY'pos : 0 < Y' := by grind
  generalize hKd : X1*Y-X*Y1 = K
  have hid : (X+t*X1+rX)/Y'-X/Y-t*(K/(Y*Y)) =
      (rX*(Y*Y)-X*Y*rY-t*t*K*Y1-t*K*rY)*(Y'⁻¹*(Y⁻¹*Y⁻¹)) := by
    have h1 : Y ≠ 0 := by grind
    have h2 : Y' ≠ 0 := by grind
    subst hY' hKd
    grind
  rw [hid]
  have hiY : Y*Y⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have hiY' : Y'*Y'⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  generalize Y⁻¹ = iY at hiY ⊢
  generalize Y'⁻¹ = iY' at hiY' ⊢
  have hiY0 := inv_pos_of Y iY hYpos hiY
  have hiY'0 := inv_pos_of Y' iY' hY'pos hiY'
  have hiy0 := inv_pos_of y0 iy hy0 hiy
  have hiYle := inv_le_inv' y0 Y iy iY hy0 hY hiy hiY
  have hiY'le : iY' ≤ 2*iY := by
    have h2 : 0 < Y/2 := by grind
    have hi2 : (Y/2)*(2*iY) = 1 := by
      have : (Y/2)*(2*iY) = Y*iY := by grind
      rw [this, hiY]
    exact inv_le_inv' (Y/2) Y' (2*iY) iY' h2 hY'lo hi2 hiY'
  have hw0 : 0 ≤ iY'*(iY*iY) := Rat.le_of_lt (Rat.mul_pos hiY'0 (Rat.mul_pos hiY0 hiY0))
  rw [abs_mul_nonneg_right _ _ hw0]
  have hmX : 0 ≤ mX := by have := abs_nonneg' X; grind
  have hmX1 : 0 ≤ mX1 := by have := abs_nonneg' X1; grind
  have hmY : 0 ≤ mY := by grind
  have hmY1 : 0 ≤ mY1 := by grind
  have hKb : K.abs ≤ mX1*mY+mX*mY1 := by
    rw [← hKd]
    have a1 := abs_sub_le (X1*Y) (X*Y1)
    have hYa : Y.abs ≤ mY := by rw [Rat.abs_of_nonneg (by grind)]; exact hYm
    have hY1a : Y1.abs ≤ mY1 := by rw [Rat.abs_of_nonneg hY1]; exact hY1m
    have m1 := abs_mul_le_of X1 Y mX1 mY hX1 hYa
    have m2 := abs_mul_le_of X Y1 mX mY1 hX hY1a
    grind
  generalize hKK : mX1*mY+mX*mY1 = KK at hKb
  have hKK0 : 0 ≤ KK := by have := abs_nonneg' K; grind
  have hN := ex_div_num t e X Y Y1 rX rY K c d mX mY1 KK ht0 ht1 htt (by grind) hY1 hY1m hX hKb
    hrX hrY
  have hnN0 := abs_nonneg' (rX*(Y*Y)-X*Y*rY-t*t*K*Y1-t*K*rY)
  generalize (rX*(Y*Y)-X*Y*rY-t*t*K*Y1-t*K*rY).abs = nN at hN hnN0
  have hB0 : 0 ≤ c*(Y*Y)+mX*Y*d+KK*mY1+KK*d := by
    have := Rat.mul_nonneg hc (Rat.mul_nonneg (show 0 ≤ Y by grind) (show 0 ≤ Y by grind))
    have := Rat.mul_nonneg (Rat.mul_nonneg hmX (show 0 ≤ Y by grind)) hd
    have := Rat.mul_nonneg hKK0 hmY1
    have := Rat.mul_nonneg hKK0 hd
    grind
  -- step B
  have s1 : nN*(iY'*(iY*iY)) ≤ e*(c*(Y*Y)+mX*Y*d+KK*mY1+KK*d)*(2*iY*(iY*iY)) := by
    apply mul_le_mul4 _ _ _ _ hnN0 hN hw0
    have := Rat.mul_le_mul_of_nonneg_right hiY'le (Rat.le_of_lt (Rat.mul_pos hiY0 hiY0))
    grind
  have s2 : e*(c*(Y*Y)+mX*Y*d+KK*mY1+KK*d)*(2*iY*(iY*iY)) =
      2*e*(c*iY+mX*d*(iY*iY)+KK*(mY1+d)*(iY*iY*iY)) := by grind
  have s3 : c*iY+mX*d*(iY*iY)+KK*(mY1+d)*(iY*iY*iY) ≤ c*iy+mX*d*(iy*iy)+KK*(mY1+d)*(iy*iy*iy) := by
    have q1 := Rat.mul_le_mul_of_nonneg_left hiYle hc
    have i2 := mul_le_mul4 iY iy iY iy (Rat.le_of_lt hiY0) hiYle (Rat.le_of_lt hiY0) hiYle
    have i3 := mul_le_mul4 (iY*iY) (iy*iy) iY iy (Rat.mul_nonneg (Rat.le_of_lt hiY0) (Rat.le_of_lt hiY0)) i2 (Rat.le_of_lt hiY0) hiYle
    have q2 := Rat.mul_le_mul_of_nonneg_left i2 (Rat.mul_nonneg hmX hd)
    have q3 := Rat.mul_le_mul_of_nonneg_left i3 (Rat.mul_nonneg hKK0 (show 0 ≤ mY1+d by grind))
    grind
  unfold divConst
  rw [hKK]
  have := Rat.mul_le_mul_of_nonneg_left s3 (show 0 ≤ 2*e by grind)
  grind


/-- Square-root-free expansion of a positive root: if `δ² = D² + tQ + r_Q` then
`δ − D − tQ/(2D)` is second order (`δ − D = (δ² − D²)/(δ + D)`). -/
theorem ex_root (t e δ D Q rQ cQ mQ Dmin iD : Rat)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htt : t*t ≤ e) (he0 : 0 ≤ e)
    (hD0 : 0 < Dmin) (hiD : Dmin*iD = 1) (hD : Dmin ≤ D) (hδ : 0 ≤ δ)
    (hsq : δ*δ = D*D+t*Q+rQ) (hcQ : 0 ≤ cQ) (hrQ : rQ.abs ≤ cQ*e) (hQ0 : 0 ≤ Q) (hQ : Q ≤ mQ) :
    (δ-D-t*(Q/(2*D))).abs ≤ (cQ*iD+mQ*(mQ+cQ)*(iD*iD*iD)/2)*e := by
  have hDpos : 0 < D := by grind
  have hsum : 0 < δ+D := by grind
  have hiDD : D*D⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have hiS : (δ+D)*(δ+D)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have hid : δ-D-t*(Q/(2*D)) = (2*D*rQ-t*Q*(δ-D))*(D⁻¹*(δ+D)⁻¹/2) := by
    have h1 : D ≠ 0 := by grind
    have h2 : δ+D ≠ 0 := by grind
    have hw : (δ-D)*(δ+D) = t*Q+rQ := by grind
    grind
  have hw : δ-D = (t*Q+rQ)*(δ+D)⁻¹ := by
    have h2 : δ+D ≠ 0 := by grind
    grind
  rw [hid]
  have hiDle0 : δ+D ≥ D := by grind
  generalize D⁻¹ = iDD at hiDD hw ⊢
  generalize (δ+D)⁻¹ = iS at hiS hw ⊢
  generalize δ-D = w at hw ⊢
  have hiDD0 := inv_pos_of D iDD hDpos hiDD
  have hiS0 := inv_pos_of (δ+D) iS hsum hiS
  have hiD0 := inv_pos_of Dmin iD hD0 hiD
  have hiSle : iS ≤ iDD := inv_le_inv' D (δ+D) iDD iS hDpos hiDle0 hiDD hiS
  have hiDDle : iDD ≤ iD := inv_le_inv' Dmin D iD iDD hD0 hD hiD hiDD
  have hmQ : 0 ≤ mQ := by grind
  have hce : 0 ≤ cQ*e := Rat.mul_nonneg hcQ he0
  -- |w| ≤ (t mQ + cQ e) iDD
  have htQ : (t*Q).abs ≤ t*mQ := by
    rw [Rat.abs_of_nonneg (Rat.mul_nonneg ht0 hQ0)]
    exact Rat.mul_le_mul_of_nonneg_left hQ ht0
  have hX : (t*Q+rQ).abs ≤ t*mQ+cQ*e := by
    have := abs_add_le (t*Q) rQ; grind
  have hwb : w.abs ≤ (t*mQ+cQ*e)*iDD := by
    rw [hw, abs_mul_nonneg_right _ _ (Rat.le_of_lt hiS0)]
    exact mul_le_mul4 _ _ _ _ (abs_nonneg' _) hX (Rat.le_of_lt hiS0) hiSle
  have hN : (2*D*rQ-t*Q*w).abs ≤ 2*D*(cQ*e)+t*mQ*((t*mQ+cQ*e)*iDD) := by
    have a1 := abs_sub_le (2*D*rQ) (t*Q*w)
    have a2 : (2*D*rQ).abs ≤ 2*D*(cQ*e) := by
      have : (2*D).abs ≤ 2*D := by rw [Rat.abs_of_nonneg (by grind)]; exact Rat.le_refl
      exact abs_mul_le_of (2*D) rQ (2*D) (cQ*e) this hrQ
    have a3 := abs_mul_le_of (t*Q) w (t*mQ) ((t*mQ+cQ*e)*iDD) htQ hwb
    grind
  have hw0 : 0 ≤ iDD*iS/2 := by have := Rat.mul_pos hiDD0 hiS0; grind
  rw [abs_mul_nonneg_right _ _ hw0]
  have s1 := Rat.mul_le_mul_of_nonneg_right hN hw0
  -- split the right-hand side
  have e1 : (2*D*(cQ*e)+t*mQ*((t*mQ+cQ*e)*iDD))*(iDD*iS/2) =
      cQ*e*iS+(t*t*(mQ*mQ)+t*(mQ*(cQ*e)))*(iDD*iDD*iS)/2 := by grind
  rw [e1] at s1
  have b1 : cQ*e*iS ≤ cQ*e*iD := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hiSle hiDDle) hce
  have b2 : t*t*(mQ*mQ)+t*(mQ*(cQ*e)) ≤ e*(mQ*mQ)+1*(mQ*(cQ*e)) := by
    have := Rat.mul_le_mul_of_nonneg_right htt (Rat.mul_nonneg hmQ hmQ)
    have := Rat.mul_le_mul_of_nonneg_right ht1 (Rat.mul_nonneg hmQ hce)
    grind
  have b3 : iDD*iDD*iS ≤ iD*iD*iD := by
    have i2 := mul_le_mul4 iDD iD iDD iD (Rat.le_of_lt hiDD0) hiDDle (Rat.le_of_lt hiDD0) hiDDle
    exact mul_le_mul4 _ _ _ _ (Rat.mul_nonneg (Rat.le_of_lt hiDD0) (Rat.le_of_lt hiDD0)) i2
      (Rat.le_of_lt hiS0) (Rat.le_trans hiSle hiDDle)
  have b4 := mul_le_mul4 _ _ _ _ (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg ht0 ht0)
      (Rat.mul_nonneg hmQ hmQ)) (Rat.mul_nonneg ht0 (Rat.mul_nonneg hmQ hce))) b2
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hiDD0) (Rat.le_of_lt hiDD0)) (Rat.le_of_lt hiS0)) b3
  have e2 : (cQ*iD+mQ*(mQ+cQ)*(iD*iD*iD)/2)*e = cQ*e*iD+(e*(mQ*mQ)+1*(mQ*(cQ*e)))*(iD*iD*iD)/2 := by
    grind
  rw [e2]
  grind


/-! ### Plane helpers -/

theorem abs_pdot_le (u v : Point Rat) : (pdot u v).abs ≤ n1 u*n1 v := by
  unfold pdot n1
  have h1 := abs_add_le (u.1*v.1) (u.2*v.2)
  have m1 := abs_mul_le u.1 v.1; have m2 := abs_mul_le u.2 v.2
  have p1 := Rat.mul_nonneg (abs_nonneg' u.1) (abs_nonneg' v.2)
  have p2 := Rat.mul_nonneg (abs_nonneg' u.2) (abs_nonneg' v.1)
  grind

theorem abs_pdet_le (u v : Point Rat) : (pdet u v).abs ≤ n1 u*n1 v := by
  unfold pdet n1
  have h1 := abs_sub_le (u.1*v.2) (u.2*v.1)
  have m1 := abs_mul_le u.1 v.2; have m2 := abs_mul_le u.2 v.1
  have p1 := Rat.mul_nonneg (abs_nonneg' u.1) (abs_nonneg' v.1)
  have p2 := Rat.mul_nonneg (abs_nonneg' u.2) (abs_nonneg' v.2)
  grind

theorem psq_nonneg (u : Point Rat) : 0 ≤ psq u := by
  unfold psq pdot
  have := ConvexUnfolding.RationalArea.rational_square_nonneg u.1; have := ConvexUnfolding.RationalArea.rational_square_nonneg u.2
  grind

theorem psq_le (u : Point Rat) : psq u ≤ n1 u*n1 u := by
  have h := abs_pdot_le u u
  have := le_abs (pdot u u)
  unfold psq; grind

theorem abs_pdot_le_of (u v : Point Rat) (A B : Rat) (hu : n1 u ≤ A) (hv : n1 v ≤ B) :
    (pdot u v).abs ≤ A*B :=
  Rat.le_trans (abs_pdot_le u v) (mul_le_mul4 _ _ _ _ (n1_nonneg u) hu (n1_nonneg v) hv)

theorem abs_pdet_le_of (u v : Point Rat) (A B : Rat) (hu : n1 u ≤ A) (hv : n1 v ≤ B) :
    (pdet u v).abs ≤ A*B :=
  Rat.le_trans (abs_pdet_le u v) (mul_le_mul4 _ _ _ _ (n1_nonneg u) hu (n1_nonneg v) hv)


theorem add_fst' (u v : Point Rat) : (add u v).1 = u.1+v.1 := rfl
theorem add_snd' (u v : Point Rat) : (add u v).2 = u.2+v.2 := rfl
theorem sub_fst' (u v : Point Rat) : (sub u v).1 = u.1-v.1 := rfl
theorem sub_snd' (u v : Point Rat) : (sub u v).2 = u.2-v.2 := rfl
theorem smul_fst' (c : Rat) (u : Point Rat) : (smul c u).1 = c*u.1 := rfl
theorem smul_snd' (c : Rat) (u : Point Rat) : (smul c u).2 = c*u.2 := rfl

theorem eq_add_sub (U u : Point Rat) : U = add u (sub U u) := by
  apply Prod.ext
  · rw [add_fst', sub_fst']; grind
  · rw [add_snd', sub_snd']; grind

theorem pdot_add (u eu v ev : Point Rat) :
    pdot (add u eu) (add v ev) = pdot u v+(pdot u ev+pdot eu v+pdot eu ev) := by
  unfold pdot; rw [add_fst', add_snd', add_fst', add_snd']; grind

theorem pdet_add (u eu v ev : Point Rat) :
    pdet (add u eu) (add v ev) = pdet u v+(pdet u ev+pdet eu v+pdet eu ev) := by
  unfold pdet; rw [add_fst', add_snd', add_fst', add_snd']; grind

/-- The vector `a v − b u` with `crossQ u v a b = psq (wvec u v a b)`. -/
def wvec (u v : Point Rat) (a b : Rat) : Point Rat := (a*v.1-b*u.1, a*v.2-b*u.2)

theorem crossQ_eq (u v : Point Rat) (a b : Rat) : crossQ u v a b = psq (wvec u v a b) := by
  unfold crossQ psq pdot wvec; rfl

/-- Remainder of `|u'|² = |U|² + t α²`. -/
theorem rem_S (u eu : Point Rat) (a ea t e P : Rat) (hP : 1 ≤ P) (hu : n1 u ≤ P) (ha : a.abs ≤ P)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1) (heu : n1 eu ≤ e) (hea : ea.abs ≤ e) :
    (psq (add u eu)+t*((a+ea)*(a+ea))-psq u-t*(a*a)).abs ≤ 6*P*e := by
  have hid : psq (add u eu)+t*((a+ea)*(a+ea))-psq u-t*(a*a) =
      2*pdot u eu+psq eu+t*(2*(a*ea)+ea*ea) := by
    unfold psq; rw [pdot_add]; unfold pdot; grind
  rw [hid]
  have b1 : (2*pdot u eu).abs ≤ 2*(P*e) := by
    have := abs_pdot_le_of u eu P e hu heu
    have h2 : (2:Rat).abs ≤ 2 := by decide
    exact abs_mul_le_of 2 _ 2 (P*e) h2 this
  have b2 : (psq eu).abs ≤ e := by
    rw [Rat.abs_of_nonneg (psq_nonneg eu)]
    have := psq_le eu
    have := mul_le_mul4 _ _ _ _ (n1_nonneg eu) heu (n1_nonneg eu) heu
    have := Rat.mul_le_mul_of_nonneg_left he1 he0
    grind
  have b3 : (t*(2*(a*ea)+ea*ea)).abs ≤ 1*(2*(P*e)+e) := by
    have ht' : t.abs ≤ 1 := by rw [Rat.abs_of_nonneg ht0]; exact ht1
    apply abs_mul_le_of _ _ _ _ ht'
    have c1 := abs_add_le (2*(a*ea)) (ea*ea)
    have c2 : (2*(a*ea)).abs ≤ 2*(P*e) :=
      abs_mul_le_of 2 _ 2 (P*e) (by decide) (abs_mul_le_of a ea P e ha hea)
    have c3 : (ea*ea).abs ≤ e*1 := abs_mul_le_of ea ea e 1 hea (Rat.le_trans hea he1)
    grind
  have s := abs_add_le (2*pdot u eu+psq eu) (t*(2*(a*ea)+ea*ea))
  have s' := abs_add_le (2*pdot u eu) (psq eu)
  have hPe : e ≤ P*e := by have := Rat.mul_le_mul_of_nonneg_right hP he0; grind
  grind

/-- Remainder of `u'·v' = U·V + t α β`. -/
theorem rem_A (u eu v ev : Point Rat) (a ea b eb t e P : Rat) (hP : 1 ≤ P) (hu : n1 u ≤ P) (hv : n1 v ≤ P)
    (ha : a.abs ≤ P) (hb : b.abs ≤ P) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (heu : n1 eu ≤ e) (hev : n1 ev ≤ e) (hea : ea.abs ≤ e) (heb : eb.abs ≤ e) :
    (pdot (add u eu) (add v ev)+t*((a+ea)*(b+eb))-pdot u v-t*(a*b)).abs ≤ 6*P*e := by
  have hid : pdot (add u eu) (add v ev)+t*((a+ea)*(b+eb))-pdot u v-t*(a*b) =
      (pdot u ev+pdot eu v+pdot eu ev)+t*(a*eb+ea*b+ea*eb) := by
    rw [pdot_add]; grind
  rw [hid]
  have b1 := abs_pdot_le_of u ev P e hu hev
  have b2 := abs_pdot_le_of eu v e P heu hv
  have b3 := abs_pdot_le_of eu ev e 1 heu (Rat.le_trans hev he1)
  have b4 : (t*(a*eb+ea*b+ea*eb)).abs ≤ 1*(P*e+e*P+e*1) := by
    have ht' : t.abs ≤ 1 := by rw [Rat.abs_of_nonneg ht0]; exact ht1
    apply abs_mul_le_of _ _ _ _ ht'
    have c1 := abs_add_le (a*eb+ea*b) (ea*eb)
    have c2 := abs_add_le (a*eb) (ea*b)
    have d1 := abs_mul_le_of a eb P e ha heb
    have d2 := abs_mul_le_of ea b e P hea hb
    have d3 := abs_mul_le_of ea eb e 1 hea (Rat.le_trans heb he1)
    grind
  have s := abs_add_le (pdot u ev+pdot eu v+pdot eu ev) (t*(a*eb+ea*b+ea*eb))
  have s1 := abs_add_le (pdot u ev+pdot eu v) (pdot eu ev)
  have s2 := abs_add_le (pdot u ev) (pdot eu v)
  have hPe : e ≤ P*e := by have := Rat.mul_le_mul_of_nonneg_right hP he0; grind
  grind


theorem psq_sub_psq (w' w : Point Rat) : psq w'-psq w = pdot (sub w' w) (add w' w) := by
  unfold psq pdot; rw [sub_fst', sub_snd', add_fst', add_snd']; grind

theorem n1_smul_le_of (c : Rat) (u : Point Rat) (A B : Rat) (hc : c.abs ≤ A) (hu : n1 u ≤ B) :
    n1 (smul c u) ≤ A*B :=
  Rat.le_trans (n1_smul_le c u) (mul_le_mul4 _ _ _ _ (abs_nonneg' c) hc (n1_nonneg u) hu)

theorem wvec_diff (u eu v ev : Point Rat) (a ea b eb : Rat) :
    sub (wvec (add u eu) (add v ev) (a+ea) (b+eb)) (wvec u v a b) =
      sub (add (add (smul a ev) (smul ea v)) (smul ea ev)) (add (add (smul b eu) (smul eb u)) (smul eb eu)) := by
  unfold wvec
  apply Prod.ext
  · simp only [sub_fst', add_fst', smul_fst']; grind
  · simp only [sub_snd', add_snd', smul_snd']; grind

theorem wvec_eq (u v : Point Rat) (a b : Rat) : wvec u v a b = sub (smul a v) (smul b u) := by
  unfold wvec; rfl

/-- Remainder of `δ'² = det(U,V)² + t |α V − β U|²` against `D² + t |a v − b u|²`. -/
theorem rem_Q (u eu v ev : Point Rat) (a ea b eb t e P D : Rat) (hP : 1 ≤ P) (hu : n1 u ≤ P) (hv : n1 v ≤ P)
    (ha : a.abs ≤ P) (hb : b.abs ≤ P) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (heu : n1 eu ≤ e) (hev : n1 ev ≤ e) (hea : ea.abs ≤ e) (heb : eb.abs ≤ e)
    (hD : D*D = pdet u v*pdet u v) :
    (pdet (add u eu) (add v ev)*pdet (add u eu) (add v ev)+
      t*crossQ (add u eu) (add v ev) (a+ea) (b+eb)-(D*D+t*crossQ u v a b)).abs ≤ g3cQ P*e := by
  have hPe : e ≤ P*e := by have := Rat.mul_le_mul_of_nonneg_right hP he0; grind
  have hPP : P ≤ P*P := by have := Rat.mul_le_mul_of_nonneg_left hP (show 0 ≤ P by grind); grind
  have hP0 : 0 ≤ P := by grind
  -- (i) the determinant part
  generalize hrd : pdet u ev+pdet eu v+pdet eu ev = rd
  have hrdb : rd.abs ≤ 3*P*e := by
    rw [← hrd]
    have b1 := abs_pdet_le_of u ev P e hu hev
    have b2 := abs_pdet_le_of eu v e P heu hv
    have b3 := abs_pdet_le_of eu ev e 1 heu (Rat.le_trans hev he1)
    have s1 := abs_add_le (pdet u ev+pdet eu v) (pdet eu ev)
    have s2 := abs_add_le (pdet u ev) (pdet eu v)
    grind
  have hdb : (pdet u v).abs ≤ P*P := abs_pdet_le_of u v P P hu hv
  have hdet : pdet (add u eu) (add v ev)*pdet (add u eu) (add v ev)-D*D = rd*(2*pdet u v+rd) := by
    rw [pdet_add, hrd, hD]; grind
  have hdetb : (rd*(2*pdet u v+rd)).abs ≤ (3*P*e)*(5*(P*P)) := by
    apply abs_mul_le_of _ _ _ _ hrdb
    have := abs_add_le (2*pdet u v) rd
    have h2 : (2*pdet u v).abs ≤ 2*(P*P) := abs_mul_le_of 2 _ 2 (P*P) (by decide) hdb
    have : 3*P*e ≤ 3*(P*P) := by
      have := Rat.mul_le_mul_of_nonneg_left he1 (show 0 ≤ 3*P by grind); grind
    grind
  -- (ii) the cross part
  have hw := wvec_diff u eu v ev a ea b eb
  generalize hw' : wvec (add u eu) (add v ev) (a+ea) (b+eb) = w' at hw
  generalize hw0 : wvec u v a b = w at hw
  have hdw : n1 (sub w' w) ≤ 6*P*e := by
    rw [hw]
    have c1 := n1_sub_le (add (add (smul a ev) (smul ea v)) (smul ea ev)) (add (add (smul b eu) (smul eb u)) (smul eb eu))
    have c2 := n1_add_le (add (smul a ev) (smul ea v)) (smul ea ev)
    have c3 := n1_add_le (smul a ev) (smul ea v)
    have c4 := n1_add_le (add (smul b eu) (smul eb u)) (smul eb eu)
    have c5 := n1_add_le (smul b eu) (smul eb u)
    have d1 := n1_smul_le_of a ev P e ha hev
    have d2 := n1_smul_le_of ea v e P hea hv
    have d3 := n1_smul_le_of ea ev e 1 hea (Rat.le_trans hev he1)
    have d4 := n1_smul_le_of b eu P e hb heu
    have d5 := n1_smul_le_of eb u e P heb hu
    have d6 := n1_smul_le_of eb eu e 1 heb (Rat.le_trans heu he1)
    grind
  have hwb : n1 w ≤ 2*(P*P) := by
    rw [← hw0, wvec_eq]
    have := n1_sub_le (smul a v) (smul b u)
    have := n1_smul_le_of a v P P ha hv
    have := n1_smul_le_of b u P P hb hu
    grind
  have hsum : n1 (add w' w) ≤ 10*(P*P) := by
    have e1 : add w' w = add (sub w' w) (add w w) := by
      apply Prod.ext
      · simp only [add_fst', sub_fst']; grind
      · simp only [add_snd', sub_snd']; grind
    rw [e1]
    have := n1_add_le (sub w' w) (add w w)
    have := n1_add_le w w
    have : 6*P*e ≤ 6*(P*P) := by
      have := Rat.mul_le_mul_of_nonneg_left he1 (show 0 ≤ 6*P by grind); grind
    grind
  have hcr : crossQ (add u eu) (add v ev) (a+ea) (b+eb)-crossQ u v a b = pdot (sub w' w) (add w' w) := by
    rw [crossQ_eq, crossQ_eq, hw', hw0, psq_sub_psq]
  have hcrb : (pdot (sub w' w) (add w' w)).abs ≤ (6*P*e)*(10*(P*P)) := abs_pdot_le_of _ _ _ _ hdw hsum
  have hid : pdet (add u eu) (add v ev)*pdet (add u eu) (add v ev)+
      t*crossQ (add u eu) (add v ev) (a+ea) (b+eb)-(D*D+t*crossQ u v a b) =
      rd*(2*pdet u v+rd)+t*pdot (sub w' w) (add w' w) := by
    rw [← hdet, ← hcr]; grind
  rw [hid]
  have ht' : t.abs ≤ 1 := by rw [Rat.abs_of_nonneg ht0]; exact ht1
  have := abs_mul_le_of t _ 1 _ ht' hcrb
  have := abs_add_le (rd*(2*pdet u v+rd)) (t*pdot (sub w' w) (add w' w))
  unfold g3cQ
  grind


theorem le_of_sq_le (D M : Rat) (hM : 0 ≤ M) (h : D*D ≤ M*M) : D ≤ M := by
  rcases (Rat.le_total : D ≤ M ∨ M ≤ D) with h1 | h1
  · exact h1
  · rcases Rat.le_iff_lt_or_eq.mp h1 with h2 | h2
    · have hDp : 0 < D := by grind
      have a1 := Rat.mul_lt_mul_of_pos_left h2 hDp
      have a2 := Rat.mul_le_mul_of_nonneg_right h1 hM
      grind
    · rw [h2]; exact Rat.le_refl

theorem crossQ_le (u v : Point Rat) (a b P : Rat) (hu : n1 u ≤ P) (hv : n1 v ≤ P) (ha : a.abs ≤ P)
    (hb : b.abs ≤ P) : crossQ u v a b ≤ g3mQ P := by
  rw [crossQ_eq, wvec_eq]
  have h1 := psq_le (sub (smul a v) (smul b u))
  have h2 := n1_sub_le (smul a v) (smul b u)
  have h3 := n1_smul_le_of a v P P ha hv
  have h4 := n1_smul_le_of b u P P hb hu
  have hn : n1 (sub (smul a v) (smul b u)) ≤ 2*(P*P) := by grind
  have := mul_le_mul4 _ _ _ _ (n1_nonneg _) hn (n1_nonneg _) hn
  unfold g3mQ; grind

theorem crossQ_nonneg (u v : Point Rat) (a b : Rat) : 0 ≤ crossQ u v a b := by
  rw [crossQ_eq]; exact psq_nonneg _

theorem n1_pair (x y : Rat) : n1 (x,y) = x.abs+y.abs := rfl

/-- **G3a.** Per-face expansion of the shape ratio, square-root free. -/
theorem face_ratio_expansion : FaceAlgebraStatement := by
  intro u v U V a b α β t e δ D P Smin Dmin hP hu hv ha hb hS0 hS hD0 hD hDD ht0 ht1 htt he1 heu hev hea heb
    hsmall hδ hsq
  have he0 : 0 ≤ e := Rat.le_trans (Rat.mul_nonneg ht0 ht0) htt
  have hP0 : 0 ≤ P := by grind
  have hU := eq_add_sub U u
  have hV := eq_add_sub V v
  generalize sub U u = eu at hU heu
  generalize sub V v = ev at hV hev
  have hα : α = a+(α-a) := by grind
  have hβ : β = b+(β-b) := by grind
  generalize α-a = ea at hα hea
  generalize β-b = eb at hβ heb
  subst hU hV hα hβ
  have hiS : Smin*(1/Smin) = 1 := by have : Smin ≠ 0 := by grind
                                     grind
  have hiD : Dmin*(1/Dmin) = 1 := by have : Dmin ≠ 0 := by grind
                                     grind
  have hiD0 := inv_pos_of Dmin (1/Dmin) hD0 hiD
  have hPP0 : 0 ≤ P*P := Rat.mul_nonneg hP0 hP0
  have h6 : 0 ≤ 6*P := by grind
  have hsm : 2*(6*P*e) ≤ Smin := by grind
  have hpsqu : psq u ≤ P*P := Rat.le_trans (psq_le u) (mul_le_mul4 _ _ _ _ (n1_nonneg u) hu (n1_nonneg u) hu)
  have haa0 : 0 ≤ a*a := ConvexUnfolding.RationalArea.rational_square_nonneg a
  have haa : a*a ≤ P*P := by
    have := abs_mul_le_of a a P P ha ha
    rw [Rat.abs_of_nonneg haa0] at this; exact this
  have hrS := rem_S u eu a ea t e P hP hu ha ht0 ht1 he0 he1 heu hea
  -- real part
  have hre := ex_div t e (pdot u v) (pdot (add u eu) (add v ev)+t*((a+ea)*(b+eb))) (a*b) (psq u)
    (psq (add u eu)+t*((a+ea)*(a+ea))) (a*a) (6*P) (6*P) (P*P) (P*P) (P*P) (P*P) Smin (1/Smin)
    ht0 ht1 htt he0 hS0 hiS hS hpsqu haa0 haa (abs_pdot_le_of u v P P hu hv) (abs_mul_le_of a b P P ha hb)
    h6 h6 (rem_A u eu v ev a ea b eb t e P hP hu hv ha hb ht0 ht1 he0 he1 heu hev hea heb)
    (by have := hrS; grind) hsm
  -- imaginary part: the root expansion first
  have hQ0 := crossQ_nonneg u v a b
  have hQ := crossQ_le u v a b P hu hv ha hb
  have hrQ := rem_Q u eu v ev a ea b eb t e P D hP hu hv ha hb ht0 ht1 he0 he1 heu hev hea heb hDD
  have hroot := ex_root t e δ D (crossQ u v a b)
    (δ*δ-D*D-t*crossQ u v a b) (g3cQ P) (g3mQ P) Dmin (1/Dmin) ht0 ht1 htt he0 hD0 hiD hD hδ (by grind)
    (by unfold g3cQ; have := Rat.mul_nonneg hPP0 hP0; grind) (by rw [hsq]; grind) hQ0 hQ
  have hDpos : 0 < D := by grind
  have hDle : D ≤ P*P := by
    apply le_of_sq_le D (P*P) hPP0
    rw [hDD]
    have := abs_pdet_le_of u v P P hu hv
    have h := mul_le_mul4 _ _ _ _ (abs_nonneg' _) this (abs_nonneg' _) this
    have e1 : (pdet u v).abs*(pdet u v).abs = pdet u v*pdet u v := by
      unfold Rat.abs; split <;> grind
    grind
  have hDa : D.abs ≤ P*P := by rw [Rat.abs_of_nonneg (by grind)]; exact hDle
  have hX1 : (crossQ u v a b/(2*D)).abs ≤ g3mQ P*(1/Dmin)/2 := by
    have hiDD : D*(1/D) = 1 := by have : D ≠ 0 := by grind
                                  grind
    have hle := inv_le_inv' Dmin D (1/Dmin) (1/D) hD0 hD hiD hiDD
    have e1 : crossQ u v a b/(2*D) = crossQ u v a b*(1/D)/2 := by
      have : D ≠ 0 := by grind
      grind
    rw [e1]
    have hiDD0 := inv_pos_of D (1/D) hDpos hiDD
    rw [Rat.abs_of_nonneg (by have := Rat.mul_nonneg hQ0 (Rat.le_of_lt hiDD0); grind)]
    have := mul_le_mul4 _ _ _ _ hQ0 hQ (Rat.le_of_lt hiDD0) hle
    grind
  have hcD0 : 0 ≤ g3cD P (1/Dmin) := by
    unfold g3cD g3cQ g3mQ
    have a1 := Rat.mul_nonneg (Rat.mul_nonneg hPP0 hP0) (Rat.le_of_lt hiD0)
    have a2 : 0 ≤ P*P*P*P := Rat.mul_nonneg (Rat.mul_nonneg hPP0 hP0) hP0
    have a3 : 0 ≤ P*P*P := Rat.mul_nonneg hPP0 hP0
    have a4 : 0 ≤ (1/Dmin)*(1/Dmin)*(1/Dmin) :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hiD0) (Rat.le_of_lt hiD0)) (Rat.le_of_lt hiD0)
    have a5 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 4*(P*P*P*P) by grind)
      (show 0 ≤ 4*(P*P*P*P)+75*(P*P*P) by grind)) a4
    grind
  have him := ex_div t e D δ (crossQ u v a b/(2*D)) (psq u) (psq (add u eu)+t*((a+ea)*(a+ea))) (a*a)
    (g3cD P (1/Dmin)) (6*P) (P*P) (g3mQ P*(1/Dmin)/2) (P*P) (P*P) Smin (1/Smin)
    ht0 ht1 htt he0 hS0 hiS hS hpsqu haa0 haa hDa hX1 hcD0 h6 (by unfold g3cD; grind)
    (by have := hrS; grind) hsm
  -- assemble
  unfold finalRatio footRatio firstRatio
  have e1 : sub (sub ((pdot (add u eu) (add v ev)+t*((a+ea)*(b+eb)))/(psq (add u eu)+t*((a+ea)*(a+ea))),
      δ/(psq (add u eu)+t*((a+ea)*(a+ea)))) (pdot u v/psq u, D/psq u))
      (smul t ((a*b*psq u-pdot u v*(a*a))/(psq u*psq u), (crossQ u v a b/(2*D)*psq u-D*(a*a))/(psq u*psq u))) =
      ((pdot (add u eu) (add v ev)+t*((a+ea)*(b+eb)))/(psq (add u eu)+t*((a+ea)*(a+ea)))-pdot u v/psq u-
          t*((a*b*psq u-pdot u v*(a*a))/(psq u*psq u)),
       δ/(psq (add u eu)+t*((a+ea)*(a+ea)))-D/psq u-t*((crossQ u v a b/(2*D)*psq u-D*(a*a))/(psq u*psq u))) := by
    apply Prod.ext
    · simp only [sub_fst', smul_fst']
    · simp only [sub_snd', smul_snd']
  rw [e1, n1_pair]
  unfold g3Const
  grind


theorem one_fst' : one.1 = 1 := rfl
theorem one_snd' : one.2 = 0 := rfl

theorem cmul_fst' (w u : Point Rat) : (cmul w u).1 = w.1*u.1-w.2*u.2 := rfl
theorem cmul_snd' (w u : Point Rat) : (cmul w u).2 = w.1*u.2+w.2*u.1 := rfl

theorem n1_cinv (w : Point Rat) (hw : 0 < psq w) : n1 (cinv w) = n1 w*(1/psq w) := by
  unfold cinv n1
  have hiw : 0 < 1/psq w := by have := inv_pos_of (psq w) (1/psq w) hw (by grind); exact this
  have e1 : w.1/psq w = w.1*(1/psq w) := by grind
  have e2 : -w.2/psq w = (-w.2)*(1/psq w) := by grind
  simp only []
  rw [e1, e2, abs_mul_nonneg_right _ _ (Rat.le_of_lt hiw), abs_mul_nonneg_right _ _ (Rat.le_of_lt hiw),
    Rat.abs_neg]
  grind

/-- **G3b.** An additive first-order expansion of a nonzero complex number is a multiplicative one:
`w' = w + t w₁ + r` gives `w' = w (1 + t (w₁/w) + r/w)`, `n1 (r/w) ≤ n1 r · n1 w / |w|²`. -/
theorem mul_form (w w1 r w' : Point Rat) (t : Rat) (hw : 0 < psq w) (h : w' = add (add w (smul t w1)) r) :
    w' = cmul w (add one (add (smul t (cmul w1 (cinv w))) (cmul r (cinv w)))) ∧
      n1 (cmul r (cinv w)) ≤ n1 r*(n1 w*(1/psq w)) := by
  refine ⟨?_, ?_⟩
  · subst h
    have hne : psq w ≠ 0 := by grind
    have hp : psq w = w.1*w.1+w.2*w.2 := rfl
    apply Prod.ext
    · simp only [cmul_fst', cmul_snd', add_fst', add_snd', smul_fst', smul_snd', one_fst', one_snd']
      unfold cinv
      simp only []
      rw [hp] at hne ⊢
      grind
    · simp only [cmul_fst', cmul_snd', add_fst', add_snd', smul_fst', smul_snd', one_fst', one_snd']
      unfold cinv
      simp only []
      rw [hp] at hne ⊢
      grind
  · rw [← n1_cinv w hw]; exact n1_cmul_le r (cinv w)

end ConvexUnfolding.SectionI.PropW
