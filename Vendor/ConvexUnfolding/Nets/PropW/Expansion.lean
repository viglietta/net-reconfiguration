module

public import ConvexUnfolding.Development.PlaneRigidity

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, step (ii): exact rational expansion lemmas (Taylor/perturbation algebra)

Module `ConvexUnfolding.Nets.PropW.Expansion`, namespace `ConvexUnfolding.SectionI.PropW`.

Rational, `sqrt`-free replacements for the analytic estimates of the design notes §§7–8
(Lemma 9 = FHT T1, Lemma 10, Lemma 11 = FHT T3). Points of `ℚ²` are read as complex numbers:
`cmul w u = PlaneRigidity.hinge u w.1 w.2` is the product `w·u`, and the norm is the `ℓ¹` norm
`n1 u = |u.1| + |u.2|`, which is submultiplicative for complex multiplication (`n1_cmul_le`).
This replaces the rotation-angle bookkeeping of the prose: in a development each hinge edge is the
parent's hinge edge times a *shape ratio* (`ConvexUnfolding.Nets.PropW.Development`), so developed edges are products of
ratios, and the relative error of a product of `F` ratios is controlled additively by
`prod_expansion` (no `exp`, no `arctan`, no square roots).

Proved:

* `Rat.abs` toolkit: `abs_le_of`, `le_abs`, `neg_abs_le`, `abs_add_le`, `abs_mul_le`;
* `n1`, `n1_add_le`, `n1_sub_le`, `n1_smul_le`, **`n1_cmul_le`** (`n1 (w·u) ≤ n1 w · n1 u`),
  **`det_abs_le`** (`|det u v| ≤ n1 u · n1 v`);
* **`prod_expansion`**: for `a₁,…,a_n` with `S = Σ n1 aᵢ ≤ 1`,
  `n1 (Π (1 + aᵢ) − 1 − Σ aᵢ) ≤ S²` and `n1 (Π (1 + aᵢ) − 1) ≤ S + S²`;
* **`det_expansion`** (Lemma 10's remainder, exact form): for `E = E₀ + t E₁ + r_E`,
  `W = W₀ + t W₁ + r_W` with `n1`-bounds `a,b,c` and `a',b',c'`, `t ≥ 0`:
  `|det E W − det E₀ W₀ − t (det E₁ W₀ + det E₀ W₁)| ≤ t² b b' + (a + t b) c' + c (a' + t b' + c')`;
* `det_lower`: the resulting lower bound `det E W ≥ det E₀ W₀ + t·row − R`, and its two uses:
  `det_pos_of_zero_comparison` (a zero comparison with certified row `≥ m` stays `≥ t m/2` once the
  remainder is `≤ t m/2`) and `det_pos_of_gap` (a comparison `≥ g` stays `≥ g/2` once
  `t |row| + R ≤ g/2`).

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity

/-! ### `Rat.abs` -/

theorem le_abs (x : Rat) : x ≤ x.abs := by
  unfold Rat.abs; split <;> grind

theorem neg_abs_le (x : Rat) : -x.abs ≤ x := by
  unfold Rat.abs; split <;> grind

theorem abs_nonneg' (x : Rat) : 0 ≤ x.abs := by
  unfold Rat.abs; split <;> grind

theorem abs_le_of (x M : Rat) (h1 : -M ≤ x) (h2 : x ≤ M) : x.abs ≤ M := by
  unfold Rat.abs; split <;> grind

theorem abs_add_le (x y : Rat) : (x+y).abs ≤ x.abs+y.abs := by
  have := le_abs x; have := le_abs y; have := neg_abs_le x; have := neg_abs_le y
  apply abs_le_of <;> grind

theorem abs_sub_le (x y : Rat) : (x-y).abs ≤ x.abs+y.abs := by
  have := le_abs x; have := le_abs y; have := neg_abs_le x; have := neg_abs_le y
  apply abs_le_of <;> grind

theorem abs_mul_le (x y : Rat) : (x*y).abs ≤ x.abs*y.abs := by
  have hx1 := le_abs x; have hx2 := neg_abs_le x
  have hy1 := le_abs y; have hy2 := neg_abs_le y
  have hp0 := Rat.mul_nonneg (show 0≤x.abs+x by grind) (show 0≤y.abs+y by grind)
  have hp1 := Rat.mul_nonneg (show 0≤x.abs-x by grind) (show 0≤y.abs-y by grind)
  have hp2 := Rat.mul_nonneg (show 0≤x.abs+x by grind) (show 0≤y.abs-y by grind)
  have hp3 := Rat.mul_nonneg (show 0≤x.abs-x by grind) (show 0≤y.abs+y by grind)
  apply abs_le_of <;> grind

theorem abs_neg' (x : Rat) : (-x).abs=x.abs := Rat.abs_neg

/-! ### Complex arithmetic on `ℚ²` and the `ℓ¹` norm -/

/-- Complex product `w·u`. -/
def cmul (w u : Point Rat) : Point Rat := hinge u w.1 w.2

def one : Point Rat := (1,0)

def smul (c : Rat) (u : Point Rat) : Point Rat := (c*u.1, c*u.2)

/-- The `ℓ¹` norm. -/
def n1 (u : Point Rat) : Rat := u.1.abs+u.2.abs

theorem n1_nonneg (u : Point Rat) : 0 ≤ n1 u := by
  unfold n1; have := abs_nonneg' u.1; have := abs_nonneg' u.2; grind

theorem n1_add_le (u v : Point Rat) : n1 (add u v) ≤ n1 u+n1 v := by
  unfold n1 add
  have := abs_add_le u.1 v.1; have := abs_add_le u.2 v.2
  simp only []; grind

theorem n1_sub_le (u v : Point Rat) : n1 (sub u v) ≤ n1 u+n1 v := by
  unfold n1 sub
  have := abs_sub_le u.1 v.1; have := abs_sub_le u.2 v.2
  simp only []; grind

theorem n1_smul_le (c : Rat) (u : Point Rat) : n1 (smul c u) ≤ c.abs*n1 u := by
  unfold n1 smul
  have := abs_mul_le c u.1; have := abs_mul_le c u.2
  simp only []; grind

theorem n1_cmul_le (w u : Point Rat) : n1 (cmul w u) ≤ n1 w*n1 u := by
  unfold n1 cmul hinge
  simp only []
  have h1 := abs_sub_le (w.1*u.1) (w.2*u.2)
  have h2 := abs_add_le (w.1*u.2) (w.2*u.1)
  have m1 := abs_mul_le w.1 u.1; have m2 := abs_mul_le w.2 u.2
  have m3 := abs_mul_le w.1 u.2; have m4 := abs_mul_le w.2 u.1
  grind

theorem det_abs_le (u v : Point Rat) : (det u v).abs ≤ n1 u*n1 v := by
  unfold det n1
  have h1 := abs_sub_le (u.1*v.2) (u.2*v.1)
  have m1 := abs_mul_le u.1 v.2; have m2 := abs_mul_le u.2 v.1
  have p1 := Rat.mul_nonneg (abs_nonneg' u.1) (abs_nonneg' v.1)
  have p2 := Rat.mul_nonneg (abs_nonneg' u.2) (abs_nonneg' v.2)
  grind

/-! ### Products of perturbation factors -/

/-- `Π (1 + aᵢ)`. -/
def cprod1 : List (Point Rat) → Point Rat
  | [] => one
  | a :: as => cmul (add one a) (cprod1 as)

/-- `Σ aᵢ`. -/
def csum : List (Point Rat) → Point Rat
  | [] => (0,0)
  | a :: as => add a (csum as)

/-- `Σ n1 aᵢ`. -/
def nsum : List (Point Rat) → Rat
  | [] => 0
  | a :: as => n1 a+nsum as

theorem cprod1_cons (a : Point Rat) (as : List (Point Rat)) :
    cprod1 (a :: as)=cmul (add one a) (cprod1 as) := rfl

theorem csum_cons (a : Point Rat) (as : List (Point Rat)) : csum (a :: as)=add a (csum as) := rfl

theorem n1_zero : n1 (0,0)=0 := by
  show (0:Rat).abs+(0:Rat).abs=0
  rw [Rat.abs_zero]; grind

theorem nsum_nonneg : ∀ as : List (Point Rat), 0 ≤ nsum as
  | [] => by unfold nsum; grind
  | a :: as => by unfold nsum; have := n1_nonneg a; have := nsum_nonneg as; grind

theorem n1_csum_le : ∀ as : List (Point Rat), n1 (csum as) ≤ nsum as
  | [] => by
    show n1 (0,0) ≤ 0
    rw [n1_zero]; grind
  | a :: as => by
    rw [csum_cons]
    unfold nsum
    have := n1_add_le a (csum as); have := n1_csum_le as; grind

/-- **Product expansion.** `n1 (Π(1+aᵢ) − 1 − Σ aᵢ) ≤ S²` for `S = Σ n1 aᵢ ≤ 1`. -/
theorem prod_expansion : ∀ as : List (Point Rat), nsum as ≤ 1 →
    n1 (sub (sub (cprod1 as) one) (csum as)) ≤ nsum as*nsum as
  | [] => by
    intro _
    have e : sub (sub (cprod1 []) one) (csum [])=(0,0) := by
      show sub (sub one one) (0,0)=(0,0)
      unfold sub one; apply Prod.ext <;> simp only [] <;> grind
    rw [e, n1_zero]
    show (0:Rat) ≤ 0*0
    grind
  | a :: as => by
    intro hS
    have hS0 := nsum_nonneg as
    have hx0 := n1_nonneg a
    have hS' : nsum as ≤ 1 := by unfold nsum at hS; grind
    have ih := prod_expansion as hS'
    -- P' - 1 - (a + Σ) = (P - 1 - Σ) + a·(P - 1)
    have hid : sub (sub (cprod1 (a :: as)) one) (csum (a :: as))=
        add (sub (sub (cprod1 as) one) (csum as)) (cmul a (sub (cprod1 as) one)) := by
      rw [cprod1_cons, csum_cons]
      unfold cmul hinge add sub one
      apply Prod.ext <;> simp only [] <;> grind
    have hP1 : n1 (sub (cprod1 as) one) ≤ nsum as+nsum as*nsum as := by
      have e : sub (cprod1 as) one=add (sub (sub (cprod1 as) one) (csum as)) (csum as) := by
        unfold add sub; apply Prod.ext <;> simp only [] <;> grind
      rw [e]
      have := n1_add_le (sub (sub (cprod1 as) one) (csum as)) (csum as)
      have := n1_csum_le as
      grind
    rw [hid]
    have h1 := n1_add_le (sub (sub (cprod1 as) one) (csum as)) (cmul a (sub (cprod1 as) one))
    have h2 := n1_cmul_le a (sub (cprod1 as) one)
    have h3 : n1 a*n1 (sub (cprod1 as) one) ≤ n1 a*(nsum as+nsum as*nsum as) :=
      Rat.mul_le_mul_of_nonneg_left hP1 hx0
    have h4 : n1 a*(nsum as*nsum as) ≤ n1 a*nsum as :=
      Rat.mul_le_mul_of_nonneg_left
        (by have := Rat.mul_le_mul_of_nonneg_left hS' hS0; grind) hx0
    have h5 := Rat.mul_nonneg hx0 hx0
    have e : nsum (a :: as)=n1 a+nsum as := rfl
    rw [e]
    grind

theorem prod_first (as : List (Point Rat)) (h : nsum as ≤ 1) :
    n1 (sub (cprod1 as) one) ≤ nsum as+nsum as*nsum as := by
  have e : sub (cprod1 as) one=add (sub (sub (cprod1 as) one) (csum as)) (csum as) := by
    unfold add sub; apply Prod.ext <;> simp only [] <;> grind
  rw [e]
  have := n1_add_le (sub (sub (cprod1 as) one) (csum as)) (csum as)
  have := n1_csum_le as
  have := prod_expansion as h
  grind

/-! ### Determinant expansion (Lemma 10's remainder) -/

theorem det_expansion (E0 E1 rE W0 W1 rW : Point Rat) (t a b c a' b' c' : Rat) (ht : 0 ≤ t)
    (hE0 : n1 E0 ≤ a) (hE1 : n1 E1 ≤ b) (hrE : n1 rE ≤ c)
    (hW0 : n1 W0 ≤ a') (hW1 : n1 W1 ≤ b') (hrW : n1 rW ≤ c') :
    (det (add (add E0 (smul t E1)) rE) (add (add W0 (smul t W1)) rW)-det E0 W0-
        t*(det E1 W0+det E0 W1)).abs ≤
      t*t*b*b'+(a+t*b)*c'+c*(a'+t*b'+c') := by
  have hid : det (add (add E0 (smul t E1)) rE) (add (add W0 (smul t W1)) rW)-det E0 W0-
      t*(det E1 W0+det E0 W1)=
      t*t*det E1 W1+det (add E0 (smul t E1)) rW+det rE (add (add W0 (smul t W1)) rW) := by
    unfold det add smul; simp only []; grind
  rw [hid]
  have hb0 : 0 ≤ b := by have := n1_nonneg E1; grind
  have hb0' : 0 ≤ b' := by have := n1_nonneg W1; grind
  have hc0 : 0 ≤ c := by have := n1_nonneg rE; grind
  have hc0' : 0 ≤ c' := by have := n1_nonneg rW; grind
  have hA := abs_add_le (t*t*det E1 W1+det (add E0 (smul t E1)) rW) (det rE (add (add W0 (smul t W1)) rW))
  have hB := abs_add_le (t*t*det E1 W1) (det (add E0 (smul t E1)) rW)
  -- term 1
  have htt : 0 ≤ t*t := Rat.mul_nonneg ht ht
  have h1a := abs_mul_le (t*t) (det E1 W1)
  have h1b : (t*t).abs=t*t := Rat.abs_of_nonneg htt
  have h1c := det_abs_le E1 W1
  have h1d : n1 E1*n1 W1 ≤ b*b' := by
    have := Rat.mul_le_mul_of_nonneg_right hE1 (n1_nonneg W1)
    have := Rat.mul_le_mul_of_nonneg_left hW1 hb0
    grind
  have h1 : (t*t*det E1 W1).abs ≤ t*t*(b*b') := by
    rw [h1b] at h1a
    have := Rat.mul_le_mul_of_nonneg_left (show (det E1 W1).abs ≤ b*b' by grind) htt
    grind
  -- term 2
  have h2a := det_abs_le (add E0 (smul t E1)) rW
  have h2b : n1 (add E0 (smul t E1)) ≤ a+t*b := by
    have := n1_add_le E0 (smul t E1)
    have := n1_smul_le t E1
    have e : t.abs=t := Rat.abs_of_nonneg ht
    rw [e] at this
    have := Rat.mul_le_mul_of_nonneg_left hE1 ht
    grind
  have h2 : (det (add E0 (smul t E1)) rW).abs ≤ (a+t*b)*c' := by
    have := Rat.mul_le_mul_of_nonneg_right h2b (n1_nonneg rW)
    have hapos : 0 ≤ a+t*b := by have := n1_nonneg (add E0 (smul t E1)); grind
    have := Rat.mul_le_mul_of_nonneg_left hrW hapos
    grind
  -- term 3
  have h3a := det_abs_le rE (add (add W0 (smul t W1)) rW)
  have h3b : n1 (add (add W0 (smul t W1)) rW) ≤ a'+t*b'+c' := by
    have := n1_add_le (add W0 (smul t W1)) rW
    have := n1_add_le W0 (smul t W1)
    have := n1_smul_le t W1
    have e : t.abs=t := Rat.abs_of_nonneg ht
    rw [e] at this
    have := Rat.mul_le_mul_of_nonneg_left hW1 ht
    grind
  have h3 : (det rE (add (add W0 (smul t W1)) rW)).abs ≤ c*(a'+t*b'+c') := by
    have := Rat.mul_le_mul_of_nonneg_left h3b (n1_nonneg rE)
    have hpos : 0 ≤ a'+t*b'+c' := by have := n1_nonneg (add (add W0 (smul t W1)) rW); grind
    have := Rat.mul_le_mul_of_nonneg_right hrE hpos
    grind
  grind

theorem det_lower (E0 E1 rE W0 W1 rW : Point Rat) (t a b c a' b' c' : Rat) (ht : 0 ≤ t)
    (hE0 : n1 E0 ≤ a) (hE1 : n1 E1 ≤ b) (hrE : n1 rE ≤ c)
    (hW0 : n1 W0 ≤ a') (hW1 : n1 W1 ≤ b') (hrW : n1 rW ≤ c') :
    det E0 W0+t*(det E1 W0+det E0 W1)-(t*t*b*b'+(a+t*b)*c'+c*(a'+t*b'+c')) ≤
      det (add (add E0 (smul t E1)) rE) (add (add W0 (smul t W1)) rW) := by
  have h := det_expansion E0 E1 rE W0 W1 rW t a b c a' b' c' ht hE0 hE1 hrE hW0 hW1 hrW
  have := neg_abs_le (det (add (add E0 (smul t E1)) rE) (add (add W0 (smul t W1)) rW)-det E0 W0-
        t*(det E1 W0+det E0 W1))
  grind

/-- A zero comparison with a certified first-order row stays positive. -/
theorem det_pos_of_zero_comparison (E0 E1 rE W0 W1 rW : Point Rat) (t a b c a' b' c' m : Rat)
    (ht : 0 < t)
    (hE0 : n1 E0 ≤ a) (hE1 : n1 E1 ≤ b) (hrE : n1 rE ≤ c)
    (hW0 : n1 W0 ≤ a') (hW1 : n1 W1 ≤ b') (hrW : n1 rW ≤ c')
    (hzero : det E0 W0=0) (hrow : m ≤ det E1 W0+det E0 W1)
    (hrem : t*t*b*b'+(a+t*b)*c'+c*(a'+t*b'+c') ≤ t*m/2) :
    t*m/2 ≤ det (add (add E0 (smul t E1)) rE) (add (add W0 (smul t W1)) rW) := by
  have h := det_lower E0 E1 rE W0 W1 rW t a b c a' b' c' (Rat.le_of_lt ht) hE0 hE1 hrE hW0 hW1 hrW
  have := Rat.mul_le_mul_of_nonneg_left hrow (Rat.le_of_lt ht)
  grind

/-- A strictly positive comparison stays at least half its size. -/
theorem det_pos_of_gap (E0 E1 rE W0 W1 rW : Point Rat) (t a b c a' b' c' g : Rat)
    (ht : 0 ≤ t)
    (hE0 : n1 E0 ≤ a) (hE1 : n1 E1 ≤ b) (hrE : n1 rE ≤ c)
    (hW0 : n1 W0 ≤ a') (hW1 : n1 W1 ≤ b') (hrW : n1 rW ≤ c')
    (hgap : g ≤ det E0 W0)
    (hrem : t*(b*a'+a*b')+(t*t*b*b'+(a+t*b)*c'+c*(a'+t*b'+c')) ≤ g/2) :
    g/2 ≤ det (add (add E0 (smul t E1)) rE) (add (add W0 (smul t W1)) rW) := by
  have h := det_lower E0 E1 rE W0 W1 rW t a b c a' b' c' ht hE0 hE1 hrE hW0 hW1 hrW
  have r1 := det_abs_le E1 W0
  have r2 := det_abs_le E0 W1
  have hb0 : 0 ≤ b := by have := n1_nonneg E1; grind
  have ha0 : 0 ≤ a := by have := n1_nonneg E0; grind
  have q1 : n1 E1*n1 W0 ≤ b*a' := by
    have := Rat.mul_le_mul_of_nonneg_right hE1 (n1_nonneg W0)
    have := Rat.mul_le_mul_of_nonneg_left hW0 hb0
    grind
  have q2 : n1 E0*n1 W1 ≤ a*b' := by
    have := Rat.mul_le_mul_of_nonneg_right hE0 (n1_nonneg W1)
    have := Rat.mul_le_mul_of_nonneg_left hW1 ha0
    grind
  have hrow : -(b*a'+a*b') ≤ det E1 W0+det E0 W1 := by
    have := neg_abs_le (det E1 W0); have := neg_abs_le (det E0 W1)
    grind
  have := Rat.mul_le_mul_of_nonneg_left hrow ht
  grind

end ConvexUnfolding.SectionI.PropW
