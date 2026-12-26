module

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Arithmetic cores of the H2', T and selector arguments, uniform in the height `H`

Core Lean only.

The prose (the design notes = AMB, the design notes = FHT with P1 the design notes)
ends each of the arguments below with an explicit inequality between rationals. This module
proves those final inequalities, as implications between named quantities (the geometric
inputs — scores, scalar products, curvatures — are hypotheses), and shows that **none of them
needs a monotonicity assumption in `H`**: they hold for every compression `L` (hence every
`H`), or, for the selector, for every `H` that bounds the coefficient bit lengths.

Write `w = ν/T` (`ν = 2^-600`, `T ≥ 1`, so `0 < w ≤ ν`), `η = w/64`, `δ = 2^-120`.

* `lemma44_root` (AMB Lemma 4.4, roots `X_0`, `X_1`): if
  `q ≤ (ντ + η − S)·eD + M`, `S ≥ ντ + w − 2w/10^6` (owned curvature, load `≥ τT+1`, with the
  `L`-free form of the constructor's assertion (4.1)), `eD > 1/32`, `M ≤ 4δw/10^6`, then `q < −w/64`.
* `lemma44_x2` (Lemma 4.4, root `X_2`): `q ≤ (η − K)·eD`, `K ≥ w/2`, `eD > 1/16` ⇒ `q < −w/64`.
* `lemma45` (Lemma 4.5, H2'(a2)): `q ≤ −c·eD + M`, `c ≥ ν − 2w/10^6`, `eD > 1/32`,
  `M ≤ 4δw/10^6` ⇒ `q < −w/64`.
* `lemma48` (Lemma 4.8, H2'(b)): `κ > w/2`, `y > δ/2`, `d > δ·z/(2·10^6)` ⇒
  `κ·y·d > 2^-863·(w/ν)·z`. With `z = 1/(2^L N T)` the right side is `2^(-863-L)/(N T²)`, the
  threshold of case (b), and `δ z/(2·10^6)` is the source spacing bound; the factor `2^-L`
  appears on both sides, so the statement holds for **every** `L` (hence every `H`).
* `h2_step` (FHT Theorem H2 with P1 C2, repair 1): `q(p) = q(x) + λ·E·Ks`, `q(x) ≤ −μ`,
  `0 ≤ E < 32`, `Ks ≤ 24F`, `0 ≤ λ ≤ μ/(1536F)` ⇒ `q(p) ≤ −μ/2` (only the upper bound of `Ks = Σ κ` is needed).
* `selector` (AMB Lemma 6.8): for a coefficient list `c_0..c_n` (`n ≤ 272`) with
  `|c_i| < U`, every nonzero `|c_i| > 1/U`, some `c_i ≠ 0`, and `ξ = 1/(4096 U²)`,
  `|Σ c_i ξ^i| > ξ^272/(2U)`. With `U = 2^H`, `ξ = 2^-(2H+12)` and `ξ^272/(2U) = 2^-J`,
  `J = H + 272(2H+12) + 1`: this is the nonvanishing of every row at the selected reliefs, for
  **every** `H` bounding the coefficient bit lengths — so it holds at `H̄` as soon as `H̄`
  dominates Python's `H` (HGT's `coeffHeight_dominates`, conditional on `RowLibraryBound`).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.Scores

/-- `ν = 2^-600`. -/
def nu : Rat := 1/(2:Rat)^600
/-- `δ = 2^-120`. -/
def delta : Rat := 1/(2:Rat)^120

theorem nu_pos : 0 < nu := by decide +kernel
theorem delta_pos : 0 < delta := by decide +kernel
theorem delta_small : delta ≤ 1/1000 := by decide +kernel

theorem div_pos' {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

/-- `x ≤ 1` from `x·y = 1`, `y ≥ 1`, `x ≥ 0`. -/
theorem le_one_of_mul {x y : Rat} (hx : 0 ≤ x) (hy : 1 ≤ y) (hxy : x*y = 1) : x ≤ 1 := by
  have := Rat.mul_le_mul_of_nonneg_left hy hx
  grind

theorem mul_lt_mul_pos {a b c d : Rat} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcd : c < d) :
    a*c < b*d := by
  have h1 : a*c < b*c := Rat.mul_lt_mul_of_pos_right hab hc
  have h2 : b*c < b*d := Rat.mul_lt_mul_of_pos_left hcd (by grind)
  grind

/-- A negative coefficient times a quantity above `t` is below the coefficient times `t`. -/
theorem neg_mul_lt {c e t : Rat} (hc : c < 0) (he : t < e) : c*e < c*t := by
  have h : 0 < (-c)*(e-t) := Rat.mul_pos (by grind) (by grind)
  grind

/-! ## AMB Lemma 4.4, 4.5 (H2'(a1), H2'(a2)) -/

theorem lemma44_root (w nuτ S eD M q : Rat) (hw : 0 < w)
    (hS : nuτ + w - 2*w/1000000 ≤ S) (heD : 1/32 < eD) (hM : M ≤ 4*delta*w/1000000)
    (hq : q ≤ (nuτ + w/64 - S)*eD + M) : q < -(w/64) := by
  have hc : nuτ + w/64 - S < 0 := by grind
  have h1 := neg_mul_lt hc heD
  have hd := delta_small
  have h2 : delta*w ≤ (1/1000)*w := Rat.mul_le_mul_of_nonneg_right hd (by grind)
  grind

theorem lemma44_x2 (w K eD q : Rat) (hw : 0 < w) (hK : w/2 ≤ K) (heD : 1/16 < eD)
    (hq : q ≤ (w/64 - K)*eD) : q < -(w/64) := by
  have hc : w/64 - K < 0 := by grind
  have h1 := neg_mul_lt hc heD
  grind

theorem lemma45 (w c eD M q : Rat) (hw : 0 < w) (hwν : w ≤ nu)
    (hc : nu - 2*w/1000000 ≤ c) (heD : 1/32 < eD) (hM : M ≤ 4*delta*w/1000000)
    (hq : q ≤ -c*eD + M) : q < -(w/64) := by
  have hneg : -c < 0 := by grind
  have h1 := neg_mul_lt hneg heD
  have hd := delta_small
  have h2 : delta*w ≤ (1/1000)*w := Rat.mul_le_mul_of_nonneg_right hd (by grind)
  grind

/-! ## AMB Lemma 4.8 (H2'(b)), for every compression `L` -/

/-- With `z = 1/(2^L N T)` and `w = ν/T`: `κ > w/2`, `y > δ/2`, `d > δ z/(2·10^6)` give
`κ y d > 2^-863 · w/ν · z`, i.e. `κ y d > 2^(-863-L)/(N T^2)` (since `w z/ν = 1/(2^L N T^2)`).
The factor `2^-L` cancels: the statement is uniform in `L`, hence in `H`. -/
theorem lemma48 (w z κ y d : Rat) (hw : 0 < w) (hz : 0 < z)
    (hκ : w/2 < κ) (hy : delta/2 < y) (hd : delta*z/2000000 < d) :
    (1/(2:Rat)^863) * (w/nu) * z < κ*y*d := by
  have hδ := delta_pos
  have hw2 : 0 < w/2 := div_pos' hw (by decide)
  have hδ2 : 0 < delta/2 := div_pos' hδ (by decide)
  have hdz : 0 < delta*z/2000000 := div_pos' (Rat.mul_pos hδ hz) (by decide)
  have h1 : (w/2)*(delta/2) < κ*y := mul_lt_mul_pos hw2 hκ hδ2 hy
  have h2 : (w/2)*(delta/2)*(delta*z/2000000) < κ*y*d :=
    mul_lt_mul_pos (Rat.mul_pos hw2 hδ2) h1 hdz hd
  have hc : (1/(2:Rat)^863) * (1/nu) < delta*delta/8000000 := by decide +kernel
  have hwz : 0 < w*z := Rat.mul_pos hw hz
  have h3 := Rat.mul_lt_mul_of_pos_right hc hwz
  have e1 : (1/(2:Rat)^863) * (w/nu) * z = (1/(2:Rat)^863) * (1/nu) * (w*z) := by
    unfold nu; grind
  have e2 : (w/2)*(delta/2)*(delta*z/2000000) = delta*delta/8000000 * (w*z) := by grind
  rw [e1]; rw [e2] at h2
  grind

/-! ## FHT Theorem H2, the step `x ↦ p = x + λ e` (P1 C2, repair 1) -/

theorem h2_step (μ F E Ks lam qx qp : Rat) (_hμ : 0 < μ) (hF : 1 ≤ F) (hE0 : 0 ≤ E) (hE : E < 32)
    (hK1 : Ks ≤ 24*F) (hl0 : 0 ≤ lam) (hl : lam*(1536*F) ≤ μ)
    (hqx : qx ≤ -μ) (hqp : qp = qx + lam*E*Ks) : qp ≤ -(μ/2) := by
  -- |E*Ks| ≤ 32*24F
  have hEK : E*Ks ≤ 768*F := by
    by_cases hs : 0 ≤ Ks
    · have := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hE) hs
      have := Rat.mul_le_mul_of_nonneg_left hK1 (show (0:Rat) ≤ 32 by decide)
      grind
    · have : E*Ks ≤ 0 := by
        have := Rat.mul_le_mul_of_nonneg_left (show Ks ≤ 0 by grind) hE0
        grind
      grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hEK hl0
  have : lam*(E*Ks) = lam*E*Ks := by grind
  grind

/-! ## AMB Lemma 6.8: the selector, for every `H` bounding the coefficients -/

/-- Horner evaluation `Σ c_i ξ^i`. -/
def evalP (ξ : Rat) : List Rat → Rat
  | [] => 0
  | c :: cs => c + ξ * evalP ξ cs

theorem evalP_bound (U ξ : Rat) (hU : 0 < U) (hξ0 : 0 ≤ ξ) (hξ : ξ*(2*U) ≤ U) :
    ∀ cs : List Rat, (∀ c, c ∈ cs → -U < c ∧ c < U) → -(2*U) ≤ evalP ξ cs ∧ evalP ξ cs ≤ 2*U
  | [], _ => by simp only [evalP]; grind
  | c :: cs, h => by
    have hc := h c (by simp)
    obtain ⟨ih1, ih2⟩ := evalP_bound U ξ hU hξ0 hξ cs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have a1 := Rat.mul_le_mul_of_nonneg_left ih2 hξ0
    have a2 := Rat.mul_le_mul_of_nonneg_left ih1 hξ0
    simp only [evalP]
    constructor <;> grind

theorem pow_le_one (ξ : Rat) (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) : ∀ n : Nat, ξ^n ≤ 1
  | 0 => by simp
  | n+1 => by
    have ih := pow_le_one ξ h0 h1 n
    rw [Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_right ih h0
    grind

theorem pow_nonneg' (ξ : Rat) (h0 : 0 ≤ ξ) : ∀ n : Nat, 0 ≤ ξ^n
  | 0 => by rw [Rat.pow_zero]; decide
  | n+1 => by rw [Rat.pow_succ]; exact Rat.mul_nonneg (pow_nonneg' ξ h0 n) h0

theorem pow_anti_add (ξ : Rat) (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (a : Nat) : ∀ c : Nat, ξ^(a+c) ≤ ξ^a
  | 0 => by simp
  | c+1 => by
    have ih := pow_anti_add ξ h0 h1 a c
    rw [← Nat.add_assoc, Rat.pow_succ]
    have := Rat.mul_le_mul_of_nonneg_left h1 (pow_nonneg' ξ h0 (a+c))
    grind

theorem pow_anti (ξ : Rat) (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) : ∀ a b : Nat, a ≤ b → ξ^b ≤ ξ^a := by
  intro a b hab
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact pow_anti_add ξ h0 h1 a c

/-- Core of the selector: a coefficient list of length `n+1` with a nonzero entry has
`|Σ c_i ξ^i| > ξ^n/(2U)`. -/
theorem selector_core (U : Rat) (hU : 1 ≤ U) (ξ : Rat) (hξ : ξ = 1/(4096*U*U)) :
    ∀ cs : List Rat, (∀ c, c ∈ cs → -U < c ∧ c < U) →
    (∀ c, c ∈ cs → c ≠ 0 → 1/U < c ∨ c < -(1/U)) → (∃ c, c ∈ cs ∧ c ≠ 0) →
    ξ^(cs.length-1)/(2*U) < evalP ξ cs ∨ evalP ξ cs < -(ξ^(cs.length-1)/(2*U))
  | [], _, _, hex => by obtain ⟨c, hc, _⟩ := hex; simp at hc
  | c :: cs, hb, hnz, hex => by
    have hU0 : 0 < U := by grind
    have hUU : 1 ≤ U*U := by
      have := Rat.mul_le_mul_of_nonneg_left hU (show (0:Rat) ≤ U by grind); grind
    have hξ0 : 0 < ξ := by rw [hξ]; exact div_pos' (by decide) (Rat.mul_pos (by grind) hU0)
    have hξ2U : ξ*(2*U) = 1/(2048*U) := by rw [hξ]; grind
    have hξ1 : ξ ≤ 1 :=
      le_one_of_mul (Rat.le_of_lt hξ0) (show 1 ≤ 4096*U*U by grind) (by rw [hξ]; grind)
    have hsmall : ξ*(2*U) ≤ U := by
      rw [hξ2U]
      have : 1/(2048*U) ≤ 1 :=
        le_one_of_mul (Rat.le_of_lt (div_pos' (by decide) (by grind))) (show 1 ≤ 2048*U by grind)
          (by grind)
      grind
    obtain ⟨t1, t2⟩ := evalP_bound U ξ hU0 (Rat.le_of_lt hξ0) hsmall cs
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have hpow := pow_le_one ξ (Rat.le_of_lt hξ0) hξ1 (List.length (c :: cs) - 1)
    have hpow0 := pow_nonneg' ξ (Rat.le_of_lt hξ0) (List.length (c :: cs) - 1)
    have hinvU : 1/(2*U) * (2*U) = 1 := by grind
    simp only [evalP]
    by_cases hc : c = 0
    · -- the leading coefficient vanishes: recurse
      subst hc
      have hex' : ∃ x, x ∈ cs ∧ x ≠ 0 := by
        obtain ⟨x, hx, hx0⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hx0
        · exact ⟨x, hx', hx0⟩
      have hlen : 1 ≤ cs.length := by
        obtain ⟨x, hx, _⟩ := hex'
        exact List.length_pos_of_mem hx
      have ih := selector_core U hU ξ hξ cs (fun x hx => hb x (List.mem_cons_of_mem _ hx))
        (fun x hx => hnz x (List.mem_cons_of_mem _ hx)) hex'
      rw [List.length_cons] at hpow hpow0 ⊢
      have hl' : cs.length + 1 - 1 = (cs.length - 1) + 1 := by omega
      rw [hl', Rat.pow_succ]
      rcases ih with ih | ih
      · left
        have := Rat.mul_lt_mul_of_pos_left ih hξ0
        grind
      · right
        have := Rat.mul_lt_mul_of_pos_left ih hξ0
        grind
    · have hcb := hnz c (by simp) hc
      have hq1 : ξ * evalP ξ cs ≤ ξ*(2*U) := Rat.mul_le_mul_of_nonneg_left t2 (Rat.le_of_lt hξ0)
      have hq2 : -(ξ*(2*U)) ≤ ξ * evalP ξ cs := by
        have := Rat.mul_le_mul_of_nonneg_left t1 (Rat.le_of_lt hξ0); grind
      have hgap : 1/(2048*U) + 1/(2*U) < 1/U := by
        have e : 1/(2048*U) + 1/(2*U) = (1025/2048) * (1/U) := by grind
        rw [e]
        have : 0 < 1/U := div_pos' (by decide) hU0
        grind
      have hP : ξ^(List.length (c :: cs) - 1)/(2*U) ≤ 1/(2*U) := by
        have h2U : 0 < 1/(2*U) := div_pos' (by decide) (by grind)
        have := Rat.mul_le_mul_of_nonneg_right hpow (Rat.le_of_lt h2U)
        have e : ξ^(List.length (c :: cs) - 1)/(2*U) = ξ^(List.length (c :: cs) - 1) * (1/(2*U)) := by
          grind
        grind
      rcases hcb with hcb | hcb
      · left; grind
      · right; grind

/-- **AMB Lemma 6.8 (selector), every `H`.** With `U = 2^H` and `ξ = 2^-(2H+12)`, a row with at
most 273 coefficients (degree `≤ 272`), all of absolute value `< U`, nonzero ones of absolute
value `> 1/U`, not all zero, has value of absolute value `> ξ^272/(2U) = 2^-J`. -/
theorem selector (U : Rat) (hU : 1 ≤ U) (cs : List Rat) (hlen : cs.length ≤ 273)
    (hb : ∀ c, c ∈ cs → -U < c ∧ c < U) (hnz : ∀ c, c ∈ cs → c ≠ 0 → 1/U < c ∨ c < -(1/U))
    (hex : ∃ c, c ∈ cs ∧ c ≠ 0) :
    (1/(4096*U*U))^272/(2*U) < evalP (1/(4096*U*U)) cs ∨
      evalP (1/(4096*U*U)) cs < -((1/(4096*U*U))^272/(2*U)) := by
  have hU0 : 0 < U := by grind
  have hUU : 1 ≤ U*U := by
    have := Rat.mul_le_mul_of_nonneg_left hU (show (0:Rat) ≤ U by grind); grind
  have hξ0 : 0 ≤ 1/(4096*U*U) :=
    Rat.le_of_lt (div_pos' (by decide) (Rat.mul_pos (by grind) hU0))
  have hξ1 : 1/(4096*U*U) ≤ 1 := le_one_of_mul hξ0 (show 1 ≤ 4096*U*U by grind) (by grind)
  have hmono := pow_anti (1/(4096*U*U)) hξ0 hξ1 (cs.length - 1) 272 (by omega)
  have h2U : 0 < 1/(2*U) := div_pos' (by decide) (by grind)
  have hm := Rat.mul_le_mul_of_nonneg_right hmono (Rat.le_of_lt h2U)
  have e1 : ∀ n : Nat, (1/(4096*U*U))^n/(2*U) = (1/(4096*U*U))^n * (1/(2*U)) := by
    intro n; grind
  rcases selector_core U hU _ rfl cs hb hnz hex with h | h
  · left; rw [e1] at h ⊢; grind
  · right; rw [e1] at h ⊢; grind

end ConvexUnfolding.SectionI.Fib.Scores
