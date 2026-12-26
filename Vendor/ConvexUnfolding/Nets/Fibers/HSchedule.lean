module

public import ConvexUnfolding.Polyhedron.FiniteSchedule

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exponent bookkeeping of Theorems T, H1, H2 for every coefficient height `H`

The body is built at the closed-form height `H̄ = Ext.coeffHeight x`, not at Python's `H`. This module proves, for **every** schedule input `p`
with the wrapper's margin `marginLossBits = 2` and a projected bound `Cp = some Cp` (the form
`Interface.scheduleInputs` produces, for any `H`, so in particular for `H̄`):

* `rows`: the five schedule rows (K-dom), (K-sup), (K-frame), (K-det), (K-ref) of FHT §1.1;
* `bookkeeping`: every exponent line of FHT §7 (V1–V4, T1–T8, T10, H2-side, H1-edge,
  H1-hub), with `LF = bitLength (1799 + 2N)`, `ell = determinantBits p`, `gamma = gammaExponent p`;
* `gamma_lines`: the threshold comparisons with `Γ = 2^-gamma/(N T²)` stated as exponent
  inequalities: `J + 2 < gamma` (T9, part `2^(-J-2)`), `864 + L < gamma` (H2-first in the
  repaired form `(1/2)·2^(-863-L)/(NT²) > Γ`, P1 C2), `1838 < gamma` (T9, part `2^-1837/T²`),
  `2037 < gamma` (H1-edge), `2337 ≤ gamma` (H1-hub);
* `corollaryT_lines`: `J < L` and `J + H < 16 L` (used in FHT Corollary T);
* `selector_and_source_error_lines`: `H + 1 + 272(2H+12) = J` (AMB Lemma 6.8) and
  `J + 2 < 606 + L` (AMB Lemma 6.10).

Hence the exponent side of T, H1, H2 holds at every `H`, with no monotonicity assumption: each
line is implied by the schedule rows of the same `H`. Nothing geometric is proved here
(Theorem T itself, H-ANALYTIC, (R-bits) etc. are not touched). The translation of
`a < gamma` into `2^-a/(N T^2) > Γ` (for `N, T ≥ 1`) is elementary and not formalised here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.HSchedule

open ConvexUnfolding.SectionB.FiniteSchedule

/-- `bitLength` without unfolding (keeps the inherited equation lemmas where they are). -/
theorem bitLength_def (n : Nat) : bitLength n = if n = 0 then 0 else n.log2 + 1 := rfl

theorem lt_two_pow_bitLength (n : Nat) : n < 2 ^ bitLength n := by
  rw [bitLength_def]
  by_cases h : n = 0
  · subst h; simp
  · simp only [h, ↓reduceIte]; exact Nat.lt_log2_self

theorem bitLength_le_of_lt (n b : Nat) (h : n < 2 ^ b) : bitLength n ≤ b := by
  rw [bitLength_def]
  by_cases h0 : n = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have := (Nat.log2_lt h0).mpr h
    omega

/-- `LF ≤ LN + 11`: the face-count bit length exceeds the source bit length by at most 11. -/
theorem lf_le (N : Nat) : bitLength (1799 + 2 * N) ≤ bitLength N + 11 := by
  apply bitLength_le_of_lt
  have h1 := lt_two_pow_bitLength N
  have h2 : 1 ≤ 2 ^ bitLength N := Nat.one_le_two_pow
  rw [Nat.pow_add]
  have : (2:Nat) ^ 11 = 2048 := by decide
  rw [this]
  omega

theorem determinantBits_def (p : Inputs) :
    determinantBits p = 100 + 4 * bitLength (1799 + 2 * p.N) + 10 * denominatorBits p := rfl

theorem gammaExponent_def (p : Inputs) :
    gammaExponent p = 2400 + 4 * compressionBits p.H + p.marginLossBits := rfl

theorem referenceRequirement_def (p : Inputs) :
    referenceRequirement p = 65550 + 917 + 4 * bitLength p.N + 2 * bitLength p.T +
      8 * compressionBits p.H + p.marginLossBits := rfl

theorem compressionBits_def (H : Nat) : compressionBits H = rowGapExponent H + 64 := rfl
theorem rowGapExponent_def (H : Nat) : rowGapExponent H = H + 272 * (2 * H + 12) + 1 := rfl

/-- The five schedule rows of FHT §1.1, for every input (every `H`). -/
theorem rows (p : Inputs) (hm : p.marginLossBits = 2) :
    p.A0 ≤ 2 * squeezePower p ∧
    p.A + 12 * p.Cv + 21 ≤ 3 * squeezePower p ∧
    p.A + 24 + 4 * denominatorBits p ≤ 4 * squeezePower p ∧
    p.A + determinantBits p + gammaExponent p + 1 + bitLength p.N + 2 * bitLength p.T ≤
      2 * squeezePower p ∧
    65550 + 917 + 4 * bitLength p.N + 2 * bitLength p.T + 8 * compressionBits p.H + 2 ≤
      squeezePower p := by
  obtain ⟨h1, h2, h3, h4⟩ := squeeze_constraints p
  have h5 := every_requirement p (referenceRequirement p) (by simp [requirements])
  rw [referenceRequirement_def, hm] at h5
  exact ⟨h1, h4, h2, h3, h5⟩

/-- **FHT §7, all exponent lines, for every `H`.** Here `k = squeezePower p`,
`L = compressionBits p.H`, `LN, LT, LF` the bit lengths of `N`, `T`, `1799+2N`,
`ell = determinantBits p`, `gamma = gammaExponent p`. -/
theorem bookkeeping (p : Inputs) (hm : p.marginLossBits = 2) (Cp : Nat) (hCp : p.Cp = some Cp) :
    let k := squeezePower p
    let L := compressionBits p.H
    let LN := bitLength p.N
    let LT := bitLength p.T
    let LF := bitLength (1799 + 2 * p.N)
    let ell := determinantBits p
    let gam := gammaExponent p
    -- V1, V2, V3, V4
    p.A0 ≤ 2 * k ∧ p.A ≤ 4 * k ∧ p.A + 20 + k + 12 * p.Cv + 1 ≤ 4 * k ∧
    p.A + 8 + 6 * Cp + 1 ≤ 4 * k ∧
    -- T1, T2, T3
    8 ≤ 2 * k ∧ 16 + 2 * LF ≤ 2 * k ∧ 23 + 3 * LF ≤ 4 * k ∧
    -- T4, T5, T6, T7, T8
    p.A + 2 + 2 * Cp ≤ 4 * k ∧ p.A + 22 + 2 * LF + 8 * Cp ≤ 4 * k ∧
    32 + 2 * LF + 8 * Cp ≤ ell ∧ 33 + 4 * LF ≤ p.A + ell ∧
    p.A + ell + 1 + (gam + LN + 2 * LT) ≤ 2 * k ∧
    -- T10 (both branches of delta_ref against 2^(25+2LF) t)
    1834 + 2 * L + 2 * LN + 2 * LT + 25 + 2 * LF < 2 * k ∧
    rowGapExponent p.H + p.H + 1854 + 25 + 2 * LF < 2 * k ∧
    -- H2-side, H1-edge, H1-hub
    900 + L + LN + 2 * LT + 3 * LF + 6 * Cp < 2 * k ∧
    765 + 2 * LF < 2 * k ∧ 34 + 4 * LF + 2337 + 2 * LT ≤ 2 * k := by
  intro k L LN LT LF ell gam
  obtain ⟨hdom, hsup, hframe, hdet, href⟩ := rows p hm
  have hdb := denominator_projected p Cp hCp
  have hell : ell = 100 + 4 * LF + 10 * denominatorBits p := determinantBits_def p
  have hgam : gam = 2400 + 4 * L + p.marginLossBits := gammaExponent_def p
  have hlf := lf_le p.N
  have hL : L = rowGapExponent p.H + 64 := compressionBits_def p.H
  have hJ := rowGapExponent_def p.H
  -- rows restated in the local names
  have hdet' : p.A + ell + gam + 1 + LN + 2 * LT ≤ 2 * k := hdet
  have href' : 65550 + 917 + 4 * LN + 2 * LT + 8 * L + 2 ≤ k := href
  refine ⟨hdom, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_,
    by omega, by omega, by omega, ?_, by omega, by omega⟩
  · omega
  · omega
  · omega
  · omega

/-- Threshold comparisons with `Γ = 2^-gamma/(N T²)` as exponent inequalities, every `H`. -/
theorem gamma_lines (p : Inputs) (hm : p.marginLossBits = 2) :
    rowGapExponent p.H + 2 < gammaExponent p ∧
    864 + compressionBits p.H < gammaExponent p ∧
    1838 < gammaExponent p ∧ 2037 < gammaExponent p ∧ 2337 ≤ gammaExponent p := by
  have hg := gammaExponent_def p
  have hL := compressionBits_def p.H
  omega

/-- The two inequalities between `L`, `J`, `H` used in FHT Corollary T, every `H`. -/
theorem corollaryT_lines (H : Nat) :
    rowGapExponent H < compressionBits H ∧ rowGapExponent H + H < 16 * compressionBits H := by
  have hL := compressionBits_def H
  have hJ := rowGapExponent_def H
  omega

/-- AMB Lemma 6.8: the selector bound `ξ^272/(2U)` with `U = 2^H`, `ξ = 2^-(2H+12)` is exactly
`2^-J`, every `H`; and AMB Lemma 6.10: the source error `2^13·ν 2^-L/(10^6 T) < 2^(-606-L)` is
below `2^-J/4`, i.e. `J + 2 < 606 + L`, every `H`. -/
theorem selector_and_source_error_lines (H : Nat) :
    H + 1 + 272 * (2 * H + 12) = rowGapExponent H ∧ rowGapExponent H + 2 < 606 + compressionBits H := by
  have hL := compressionBits_def H
  have hJ := rowGapExponent_def H
  omega

/-- The schedule inputs of the wrapper satisfy the hypotheses of `bookkeeping` for every `H`. -/
theorem withDefaults_hyps (N T H A A0 Cv Cp : Nat) :
    (withDefaults N T H A A0 Cv (some Cp)).marginLossBits = 2 ∧
    (withDefaults N T H A A0 Cv (some Cp)).Cp = some Cp := ⟨rfl, rfl⟩

end ConvexUnfolding.SectionI.Fib.HSchedule
