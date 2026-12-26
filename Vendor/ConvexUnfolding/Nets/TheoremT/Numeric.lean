module

public import ConvexUnfolding.Nets.TheoremT.TheoremT
public import ConvexUnfolding.Polyhedron.DyadicBounds

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T: numerical instantiation (remainders are `O(t²)`; comparison with FHT's `Γ`)

Module `ConvexUnfolding.Nets.TheoremT.Numeric`, namespace `ConvexUnfolding.SectionI.TheoremT`.

Proved (over `ℚ`):

* `cornerE_le`: if `0 ≤ t ≤ 1`, `B ≤ b₂ t²` and `Hσ ≤ s₂ t²` (W3's G3 gives `Hσ = g3Const·(4·2^A + 1)·t²`), then
  `cornerE ≤ t²·cornerE2` with the explicit `t`-free `cornerE2`;
* `remT_le`: if moreover `E ≤ e₂ t²` then `remT ≤ t²·remK` with the explicit `t`-free `remK`;
* `remT_gamma`: `t·remK ≤ Γ` ⇒ `remT ≤ Γ·t` (first inequality of FHT Theorem T);
* `T0_le`: `t·X + remT ≤ t·(X + t·remK)` (second inequality, with `X = A1 B0 + A0 B1`);
* **`gamma_row`**: with `t = 1/2^(2k)`, `remK ≤ 2^M`, `0 < N ≤ 2^LN`, `0 < T ≤ 2^LT` and the exponent row
  `M + γ + LN + 2 LT ≤ 2k`: `t·remK ≤ GammaFHT γ N T = 2^-γ/(N T²)`;
* `pow_row`: `t·X' ≤ 2^c` from `X' ≤ 2^M'` and `M' ≤ 2k + c` (for `2^(25+2LF)`-type thresholds).

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionC.DyadicBounds

theorem mul_le_mul4 (a a' b b' : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ a') (h2 : b ≤ b') : a*b ≤ a'*b' := by
  have := Rat.mul_le_mul_of_nonneg_right h1 hb
  have := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_trans ha h1)
  grind

/-- The `t`-free coefficient of `cornerE`. -/
def cornerE2 (Z b2 Hh Zc Hη s2 : Rat) (D : Nat) : Rat :=
  ((D : Rat)+1)*(Zc*(2*(Hh*(((D : Rat)*(Z+b2))*((D : Rat)*(Z+b2))+(D : Rat)*b2)))+
    (Hη+s2)*(Hh*((D : Rat)*Z)+2*(Hh*(((D : Rat)*(Z+b2))*((D : Rat)*(Z+b2))+(D : Rat)*b2)))+s2*Hh)

theorem cornerE_le (t Z B Hh Zc Hη Hσ b2 s2 : Rat) (D : Nat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hZ : 0 ≤ Z) (hB0 : 0 ≤ B) (hHh : 0 ≤ Hh) (hZc : 0 ≤ Zc) (hη : 0 ≤ Hη) (hσ0 : 0 ≤ Hσ)
    (hb2 : 0 ≤ b2) (hs2 : 0 ≤ s2) (hB : B ≤ b2*(t*t)) (hσ : Hσ ≤ s2*(t*t)) :
    cornerE t Z B Hh Zc Hη Hσ D ≤ t*t*cornerE2 Z b2 Hh Zc Hη s2 D := by
  have hD : (0 : Rat) ≤ D := Rat.natCast_nonneg
  have htt : 0 ≤ t*t := Rat.mul_nonneg ht0 ht0
  have htt1 : t*t ≤ t := by have := Rat.mul_le_mul_of_nonneg_left ht1 ht0; grind
  -- (t Z + B) ≤ t (Z + b2)
  have k1 : t*Z+B ≤ t*(Z+b2) := by
    have := Rat.mul_le_mul_of_nonneg_left htt1 hb2; grind
  have k1' : 0 ≤ t*Z+B := by have := Rat.mul_nonneg ht0 hZ; grind
  have k2 : (D : Rat)*(t*Z+B) ≤ t*((D : Rat)*(Z+b2)) := by
    have := Rat.mul_le_mul_of_nonneg_left k1 hD; grind
  have k2' : 0 ≤ (D : Rat)*(t*Z+B) := Rat.mul_nonneg hD k1'
  have k3 : ((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B)) ≤ t*t*(((D : Rat)*(Z+b2))*((D : Rat)*(Z+b2))) := by
    have := mul_le_mul4 _ _ _ _ k2' k2' k2 k2; grind
  have k4 : (D : Rat)*B ≤ t*t*((D : Rat)*b2) := by
    have := Rat.mul_le_mul_of_nonneg_left hB hD; grind
  generalize hQ : ((D : Rat)*(Z+b2))*((D : Rat)*(Z+b2))+(D : Rat)*b2=Q
  have hQ0 : 0 ≤ Q := by rw [← hQ]; have := square_nonnegative ((D : Rat)*(Z+b2)); have := Rat.mul_nonneg hD hb2; grind
  have k5 : ((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B ≤ t*t*Q := by rw [← hQ]; grind
  generalize hI : ((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B=I at k5
  have hI0 : 0 ≤ I := by rw [← hI]; have := square_nonnegative ((D : Rat)*(t*Z+B)); have := Rat.mul_nonneg hD hB0; grind
  unfold cornerE cornerE2
  rw [hI, hQ]
  have m1 : Zc*(2*(Hh*I)) ≤ t*t*(Zc*(2*(Hh*Q))) := by
    have := Rat.mul_le_mul_of_nonneg_left k5 hHh
    have := Rat.mul_le_mul_of_nonneg_left (show Hh*I ≤ Hh*(t*t*Q) by grind) (show (0:Rat) ≤ 2*Zc by grind)
    grind
  have f1 : t*Hη+Hσ ≤ t*(Hη+s2) := by have := Rat.mul_le_mul_of_nonneg_left htt1 hs2; grind
  have f1' : 0 ≤ t*Hη+Hσ := by have := Rat.mul_nonneg ht0 hη; grind
  have f2 : t*(Hh*((D : Rat)*Z))+2*(Hh*I) ≤ t*(Hh*((D : Rat)*Z)+2*(Hh*Q)) := by
    have a := Rat.mul_le_mul_of_nonneg_left k5 hHh
    have b := Rat.mul_le_mul_of_nonneg_left htt1 (show 0 ≤ Hh*Q from Rat.mul_nonneg hHh hQ0)
    grind
  have f2' : 0 ≤ t*(Hh*((D : Rat)*Z))+2*(Hh*I) := by
    have := Rat.mul_nonneg ht0 (Rat.mul_nonneg hHh (Rat.mul_nonneg hD hZ)); have := Rat.mul_nonneg hHh hI0; grind
  have m2 := mul_le_mul4 _ _ _ _ f1' f2' f1 f2
  have m3 : Hσ*Hh ≤ t*t*(s2*Hh) := by have := Rat.mul_le_mul_of_nonneg_right hσ hHh; grind
  have hsum : Zc*(2*(Hh*I))+(t*Hη+Hσ)*(t*(Hh*((D : Rat)*Z))+2*(Hh*I))+Hσ*Hh ≤
      t*t*(Zc*(2*(Hh*Q))+(Hη+s2)*(Hh*((D : Rat)*Z)+2*(Hh*Q))+s2*Hh) := by grind
  have := Rat.mul_le_mul_of_nonneg_left hsum (show (0:Rat) ≤ (D:Rat)+1 by grind)
  grind

/-- The `t`-free coefficient of `remT`. -/
def remK (e2 Bw A0 A1 B0 B1 : Rat) : Rat :=
  A1*B1+(A0+A1)*(2*Bw*e2)+(2*Bw*e2)*(B0+B1+2*Bw*e2)

theorem remT_le (t E e2 Bw A0 A1 B0 B1 : Rat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hE0 : 0 ≤ E) (he20 : 0 ≤ e2) (hE : E ≤ e2*(t*t))
    (hBw : 0 ≤ Bw) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) :
    remT t E Bw A0 A1 B0 B1 ≤ t*t*remK e2 Bw A0 A1 B0 B1 := by
  have htt : 0 ≤ t*t := Rat.mul_nonneg ht0 ht0
  have htt1 : t*t ≤ 1 := by have := Rat.mul_le_mul_of_nonneg_left ht1 ht0; grind
  have he2 : 0 ≤ e2*(t*t) := Rat.le_trans hE0 hE
  have hE1 : E ≤ e2 := by have := Rat.mul_le_mul_of_nonneg_left htt1 he20; grind
  have c0 : 0 ≤ 2*Bw*E := by have := Rat.mul_nonneg hBw hE0; grind
  have c1 : 2*Bw*E ≤ t*t*(2*Bw*e2) := by have := Rat.mul_le_mul_of_nonneg_left hE (show (0:Rat) ≤ 2*Bw by grind); grind
  have c2 : 2*Bw*E ≤ 2*Bw*e2 := by have := Rat.mul_le_mul_of_nonneg_left hE1 (show (0:Rat) ≤ 2*Bw by grind); grind
  have d1 : A0+t*A1 ≤ A0+A1 := by have := Rat.mul_le_mul_of_nonneg_right ht1 hA1; grind
  have d1' : 0 ≤ A0+t*A1 := by have := Rat.mul_nonneg ht0 hA1; grind
  have d2 : B0+t*B1+2*Bw*E ≤ B0+B1+2*Bw*e2 := by have := Rat.mul_le_mul_of_nonneg_right ht1 hB1; grind
  have d2' : 0 ≤ B0+t*B1+2*Bw*E := by have := Rat.mul_nonneg ht0 hB1; grind
  have m1 := mul_le_mul4 _ _ _ _ d1' c0 d1 c1
  have m2 := mul_le_mul4 _ _ _ _ c0 d2' c1 d2
  unfold remT remK
  have e : t*t*A1*B1=t*t*(A1*B1) := by grind
  grind

theorem remT_gamma (t E e2 Bw A0 A1 B0 B1 Γ : Rat) (ht0 : 0 ≤ t)
    (hrem : remT t E Bw A0 A1 B0 B1 ≤ t*t*remK e2 Bw A0 A1 B0 B1) (hΓ : t*remK e2 Bw A0 A1 B0 B1 ≤ Γ) :
    remT t E Bw A0 A1 B0 B1 ≤ Γ*t := by
  have := Rat.mul_le_mul_of_nonneg_right hΓ ht0
  grind

theorem T0_le (t X R K : Rat) (hR : R ≤ t*t*K) : t*X+R ≤ t*(X+t*K) := by grind

/-- FHT's threshold `Γ = 2^-γ/(N T²)`. -/
def GammaFHT (g N T : Nat) : Rat := 1/(power g*((N : Rat)*((T : Rat)*(T : Rat))))

theorem one_div_anti (x y : Rat) (hx : 0<x) (h : x ≤ y) : 1/y ≤ 1/x := by
  have hy : 0<y := by grind
  have h1 : 1/x*x=1 := Rat.div_mul_cancel (by grind)
  have hi : 0 ≤ 1/x := by simp only [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr hx)
  have h2 := Rat.mul_le_mul_of_nonneg_left h hi
  by_cases hc : 1/y ≤ 1/x
  · exact hc
  · exfalso
    have hlt : 1/x<1/y := by grind
    have := (Rat.lt_div_iff hy).mp hlt
    grind

theorem div_le_div_power (a b : Nat) (h : a ≤ b) : 1/power b ≤ 1/power a := by
  have pa := power_pos a; have pb := power_pos b
  have hm := power_mono a b h
  have h1 : 1/power a*power a=1 := Rat.div_mul_cancel (power_ne_zero a)
  have hi : 0 ≤ 1/power a := by simp only [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr pa)
  have h2 := Rat.mul_le_mul_of_nonneg_left hm hi
  by_cases hc : 1/power b ≤ 1/power a
  · exact hc
  · exfalso
    have hlt : 1/power a<1/power b := by grind
    have := (Rat.lt_div_iff pb).mp hlt
    grind

/-- **The schedule row gives `t·remK ≤ Γ`.** -/
theorem gamma_row (k M g LN LT N T : Nat) (K : Rat) (hK : K ≤ power M) (hN0 : 0<N) (hT0 : 0<T)
    (hN : (N : Rat) ≤ power LN) (hT : (T : Rat) ≤ power LT) (hrow : M+g+LN+2*LT ≤ 2*k) :
    1/power (2*k)*K ≤ GammaFHT g N T := by
  have hNp : (0 : Rat)<N := Rat.natCast_pos.mpr hN0
  have hTp : (0 : Rat)<T := Rat.natCast_pos.mpr hT0
  have hden : power g*((N : Rat)*((T : Rat)*(T : Rat))) ≤ power (g+LN+2*LT) := by
    rw [power_add, power_add, show 2*LT=LT+LT by omega, power_add]
    have a1 := mul_le_mul4 _ _ _ _ (Rat.le_of_lt hTp) (Rat.le_of_lt hTp) hT hT
    have a2 := mul_le_mul4 _ _ _ _ (Rat.le_of_lt hNp) (Rat.mul_nonneg (Rat.le_of_lt hTp) (Rat.le_of_lt hTp)) hN a1
    have a3 := Rat.mul_le_mul_of_nonneg_left a2 (power_nonneg g)
    grind
  have hdpos : 0<power g*((N : Rat)*((T : Rat)*(T : Rat))) :=
    Rat.mul_pos (power_pos g) (Rat.mul_pos hNp (Rat.mul_pos hTp hTp))
  -- 1/2^(2k)·K ≤ 2^M/2^(2k) ≤ 1/2^(g+LN+2LT) ≤ 1/den
  have s1 : 1/power (2*k)*K ≤ 1/power (2*k)*power M :=
    Rat.mul_le_mul_of_nonneg_left hK (Rat.le_of_lt (by have := power_pos (2*k); simp only [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr this))
  have s2 : 1/power (2*k)*power M ≤ 1/power (g+LN+2*LT) := by
    have e : 2*k=M+(2*k-M) := by omega
    rw [e, power_add]
    have h' := div_le_div_power (g+LN+2*LT) (2*k-M) (by omega)
    have e3 : (power (2*k-M))⁻¹*(power M)⁻¹*power M=(power (2*k-M))⁻¹ := by
      rw [Rat.mul_assoc, Rat.inv_mul_cancel _ (power_ne_zero M), Rat.mul_one]
    simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev] at h' ⊢
    rw [e3]; exact h'
  have s3 : 1/power (g+LN+2*LT) ≤ GammaFHT g N T := one_div_anti _ _ hdpos hden
  exact Rat.le_trans s1 (Rat.le_trans s2 s3)

/-- `t·X' ≤ 2^c` from `X' ≤ 2^M'`, `M' ≤ 2k + c`. -/
theorem pow_row (k M c : Nat) (X : Rat) (hX : X ≤ power M) (hrow : M ≤ 2*k+c) :
    1/power (2*k)*X ≤ power c := by
  have pk := power_pos (2*k)
  have i1 : 0 ≤ 1/power (2*k) := by simp only [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr pk)
  have s1 := Rat.mul_le_mul_of_nonneg_left hX i1
  have hm := power_mono M (2*k+c) hrow
  rw [power_add] at hm
  have k1 := Rat.mul_inv_cancel (power (2*k)) (power_ne_zero _)
  have s2 := Rat.mul_le_mul_of_nonneg_left hm i1
  simp only [Rat.div_def, Rat.one_mul] at s1 s2 ⊢
  have e : (power (2*k))⁻¹*(power (2*k)*power c)=power c := by grind
  grind

end ConvexUnfolding.SectionI.TheoremT
