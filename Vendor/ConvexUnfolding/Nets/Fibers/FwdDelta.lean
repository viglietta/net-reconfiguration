module

public import ConvexUnfolding.Nets.Fibers.FwdNum
public import ConvexUnfolding.Nets.Fibers.CutTT5
public import ConvexUnfolding.Nets.TheoremT.Row1

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `C < δ_ref` for TT3's Corollary T (i) threshold `C5 = tSched·(XCO4 16 Bw Rr D o + Γ)`

AMB hypothesis T (the design notes §1.6) uses
`δ_ref = min(2^(-2·917-2L)/(N² T²), 2^-(J+H+1854))` as the type-(s) threshold of Definition 7.1.
TT3's `corT_con_body5` (`ConvexUnfolding.Nets.TheoremT.Row1`) proves Corollary T (i) with threshold
`C5 = tSched H x · (XCO4 16 Bw Rr D o + Γ)` (FIB4b's `CT.C5`). This module proves `C5 < δ_ref`
from the definitions and the **unchanged** schedule:
* `xco4_le`: `XCO4 16 Bw Rr D o ≤ 2^(62 + 22·Cp + 2·LF)` for `0 ≤ Bw ≤ 4`, `0 ≤ Rr ≤ 16`,
  `D + 1 ≤ 2^LF` (same box as `corT_con_body5`; `PB` closure rules of `ConvexUnfolding.Nets.TheoremT.Row1` on TT3's
  bounds `WiC_16`, `ZcC_16`, `HetaC_16`);
* `exp_lines`: the two exponent lines `63 + 22 Cp + 2 LF + 1834 + 2L + 2LN + 2LT < 2k` and
  `63 + 22 Cp + 2 LF + J + H + 1854 < 2k`, from (K-ref) (`HSchedule.rows`) and the guard row
  `k ≥ 65806 + 296·Cv + LT` (`default_guardRequirement`), with `Cp ≤ Cv` (`Con.Cp_le_Cv`) and
  `LF ≤ LN + 11` (`HSchedule.lf_le`) — the check "`Cp` against `Cv`" asked for: only `22·Cp ≤ 296·Cv`
  is used;
* `c5_lt_deltaRef`: `CT.C5 H x o Bw Rr D < deltaRef …` (with `(schedule H x).k = squeezePower
  (schedP H x o)`, `Con.schedule_k`), for the reference output `o` of `x` and `D < 2^LF` exactly as in
  `corT_con_body5`;
* `thresholds_con`: `C5 < δ_ref` and `Γ < μ_*` together (the latter `FwdN.gamma_lt_muStar_sched`).

So the hypotheses `C < ds x`, `Γ < dr x` of `FwdA.TFwdSpec` / `FwdB2.TFwdSpec2` hold for TT3's
thresholds with `ds x = δ_ref`, `dr x = μ_*`. Only `propext`, `Classical.choice`, `Quot.sound`.
Nothing else of `TFwdSpec2` is proved here; the global classification is **not** proved.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.FwdD

open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionI.Interface

/-- AMB's `δ_ref = min(2^(-2·917-2L)/(N² T²), 2^-(J+H+1854))`. -/
def deltaRef (J L H N T : Nat) : Rat :=
  min (1/(power (1834+2*L)*(((N:Rat)*(N:Rat))*((T:Rat)*(T:Rat))))) (1/power (J+H+1854))

/-- **Upper bound on TT3's first-order constant** at the box `P = 16`. -/
theorem xco4_le (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat) (D LF : Nat) (hBw0 : 0 ≤ Bw)
    (hBw4 : Bw ≤ 4) (hRr0 : 0 ≤ Rr) (hRr : Rr ≤ 16) (hD : (D : Rat)+1 ≤ power LF) :
    XCO4 16 Bw Rr D o ≤ power (62+22*Con.Cp o+2*LF) := by
  have hWi := WiC_16 (Con.Cp o)
  have hZc := ZcC_16 (Con.Cp o)
  have hH := HetaC_16 (Con.Cp o)
  have hBw : PB Bw 2 := ⟨hBw0, by have : power 2=4 := by decide
                                  rw [this]; exact hBw4⟩
  have hR : PB Rr 4 := ⟨hRr0, by have : power 4=16 := by decide
                                 rw [this]; exact hRr⟩
  have hd0 : (0:Rat) ≤ (D : Rat) := Rat.natCast_nonneg
  have hd1 : PB ((D : Rat)+1) LF := ⟨by grind, hD⟩
  have hd : PB (D : Rat) LF := ⟨hd0, by grind⟩
  have e1 : XCO4 16 Bw Rr D o = XC (WiC 16 (1/power (4*Con.Cp o))) 16 (ZcC 16 (1/power (4*Con.Cp o)))
      (HetaC 16 (1/power (4*Con.Cp o)) (1/power (6*Con.Cp o))) Bw Rr D := rfl
  rw [e1]
  unfold XC VbC
  generalize WiC 16 (1/power (4*Con.Cp o))=Wi at *
  generalize ZcC 16 (1/power (4*Con.Cp o))=Zc at *
  generalize HetaC 16 (1/power (4*Con.Cp o)) (1/power (6*Con.Cp o))=Hη at *
  generalize (D : Rat)=d at *
  generalize Con.Cp o=C at *
  have hZ := pb_mul hWi hH                                  -- 36+18C
  have hdz := pb_mul hd hZ                                  -- LF+36+18C
  have h16 := pb_mul pb_16 hdz                              -- LF+40+18C
  have hzc := pb_mul hZc h16                                -- LF+50+22C
  have hh16 := pb_mul hH pb_16                              -- 31+14C
  have hs := pb_add (LF+50+22*C) hzc hh16                   -- LF+51+22C
  have hVb := pb_mul hd1 hs                                 -- 2LF+51+22C
  have hBV := pb_mul (pb_mul pb_2 hBw) hVb                  -- 2LF+54+22C
  have hBR := pb_mul (pb_mul pb_2 hBw) hR                   -- 7
  have hp1 := pb_mul hBV hBR
  have hp2 := pb_mul hBR hBV
  exact (pb_mono _ (pb_add (2*LF+61+22*C) hp1 hp2)).2

/-- The two exponent lines of `C5 < δ_ref`, from the unchanged schedule. -/
theorem exp_lines (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) :
    63+22*Con.Cp o+2*bitLength (1799+2*(schedP H x o).N)+(1834+2*compressionBits (schedP H x o).H+
        2*bitLength (schedP H x o).N+2*bitLength (schedP H x o).T) < 2*squeezePower (schedP H x o) ∧
    63+22*Con.Cp o+2*bitLength (1799+2*(schedP H x o).N)+(rowGapExponent (schedP H x o).H+
        (schedP H x o).H+1854) < 2*squeezePower (schedP H x o) := by
  have href := (Fib.HSchedule.rows (schedP H x o) rfl).2.2.2.2
  have hg := every_requirement (schedP H x o) (guardRequirement (schedP H x o)) (by simp [requirements])
  have eg : guardRequirement (schedP H x o)=65806+296*Con.Cv o+bitLength (schedP H x o).T :=
    default_guardRequirement _ _ _ _ _ _ _
  have hcv := Con.Cp_le_Cv o
  have hlf := Fib.HSchedule.lf_le (schedP H x o).N
  have hL := Fib.HSchedule.compressionBits_def (schedP H x o).H
  have hJ := Fib.HSchedule.rowGapExponent_def (schedP H x o).H
  omega

theorem le_of_add_one_le (a b : Rat) (h : a + 1 ≤ b) : a ≤ b := by grind

/-- `c·2^K ≤ 2^E`, `E + G < K` ⇒ `c < 2^-G`. -/
theorem lt_of_pow (c : Rat) (E G K : Nat) (h : c*power K ≤ power E) (hl : E+G < K) : c < 1/power G := by
  have hK : power K = power E * power (K-E) := by rw [← power_add]; congr 1; omega
  have hE := power_pos E
  have hKE := power_pos (K-E)
  have h1 : c * power (K-E) ≤ 1 := by
    rw [hK] at h
    apply Classical.byContradiction; intro hn
    have := Rat.mul_lt_mul_of_pos_right (show 1 < c * power (K-E) by grind) hE
    grind
  have h2 : power G * 2 ≤ power (K-E) := by rw [← power_succ]; exact power_mono _ _ (by omega)
  have hG := power_pos G
  have h3 : c * (power G * 2) ≤ 1 := by
    by_cases hc : c ≤ 0
    · have := Rat.mul_nonneg (show 0 ≤ -c by grind) (show 0 ≤ power G * 2 by grind)
      grind
    · have : c * (power G * 2) ≤ c * power (K-E) := Rat.mul_le_mul_of_nonneg_left h2 (by grind)
      grind
  have hi : power G * (power G)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  rw [Rat.div_def, Rat.one_mul]
  have hip : 0 < (power G)⁻¹ := Rat.inv_pos.mpr hG
  apply Classical.byContradiction; intro hn
  have hc : (power G)⁻¹ ≤ c := by grind
  have : (power G)⁻¹ * (power G * 2) ≤ c * (power G * 2) :=
    Rat.mul_le_mul_of_nonneg_right hc (by grind)
  have e : (power G)⁻¹ * (power G * 2) = 2 := by
    have : (power G)⁻¹ * (power G * 2) = (power G * (power G)⁻¹) * 2 := by grind
    rw [this, hi, Rat.one_mul]
  grind

/-- **`C5 < δ_ref`** for the reference output of `x`, in `corT_con_body5`'s box. -/
theorem c5_lt_deltaRef (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) (Bw Rr : Rat) (D : Nat)
    (hBw0 : 0 ≤ Bw) (hBw4 : Bw ≤ 4) (hRr0 : 0 ≤ Rr) (hRr16 : Rr ≤ 16)
    (hDL : D<2^bitLength (1799+2*(schedP H x o).N)) :
    Fib.CT.C5 H x o Bw Rr D < deltaRef (rowGapExponent (schedP H x o).H) (compressionBits (schedP H x o).H)
      (schedP H x o).H (schedP H x o).N (schedP H x o).T := by
  obtain ⟨_, hTt, hNl, _, hNpos, _, _, hTpos, _⟩ :=
    Con.source_link x src hx (compressionBits (H x)) (1/power (reliefExponent (H x))) o hr
  have hN0 : 0<(schedP H x o).N := by show 0<Interface.srcN x; omega
  have hT0 : 0<(schedP H x o).T := by show 0<Interface.srcT x; omega
  have hkk : (Con.schedule H x).k=squeezePower (schedP H x o) := Con.schedule_k H x o hr
  have hX := xco4_le o Bw Rr D _ hBw0 hBw4 hRr0 hRr16 (depth_power D _ hDL)
  have hΓ1 := gammaFHT_le_one (gammaExponent (schedP H x o)) _ _ hN0 hT0
  have hNr : ((schedP H x o).N : Rat)+1 ≤ power (bitLength (schedP H x o).N) :=
    depth_power _ _ (Fib.HSchedule.lt_two_pow_bitLength _)
  have hTr : ((schedP H x o).T : Rat)+1 ≤ power (bitLength (schedP H x o).T) :=
    depth_power _ _ (Fib.HSchedule.lt_two_pow_bitLength _)
  obtain ⟨l1, l2⟩ := exp_lines H x o
  have hΓ0 : 0 ≤ GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T := by
    unfold GammaFHT
    have : 0 < power (gammaExponent (schedP H x o)) * (((schedP H x o).N : Rat)*(((schedP H x o).T : Rat)*
        ((schedP H x o).T : Rat))) := by
      have hn : (0:Rat) < ((schedP H x o).N : Rat) := by exact_mod_cast hN0
      have ht : (0:Rat) < ((schedP H x o).T : Rat) := by exact_mod_cast hT0
      exact Rat.mul_pos (power_pos _) (Rat.mul_pos hn (Rat.mul_pos ht ht))
    rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr this)
  -- `C5 · 2^(2k) = XCO4 + Γ ≤ 2^E`
  have hts : tSched H x * power (2*squeezePower (schedP H x o)) = 1 := by
    unfold tSched Con.squeezeOf
    rw [hkk, show 2*squeezePower (schedP H x o) = squeezePower (schedP H x o)+squeezePower (schedP H x o) by omega,
      power_add]
    have hp := power_pos (squeezePower (schedP H x o))
    have hi : power (squeezePower (schedP H x o)) * (power (squeezePower (schedP H x o)))⁻¹ = 1 :=
      Rat.mul_inv_cancel _ (by grind)
    rw [Rat.div_def, Rat.one_mul]
    generalize power (squeezePower (schedP H x o)) = a at *
    generalize a⁻¹ = b at *
    grind
  have hE1 := power_one_le (62+22*Con.Cp o+2*bitLength (1799+2*(schedP H x o).N))
  have hE : Fib.CT.C5 H x o Bw Rr D * power (2*squeezePower (schedP H x o)) ≤
      power (63+22*Con.Cp o+2*bitLength (1799+2*(schedP H x o).N)) := by
    unfold Fib.CT.C5 Fib.CT.G
    rw [show 63+22*Con.Cp o+2*bitLength (1799+2*(schedP H x o).N) =
      (62+22*Con.Cp o+2*bitLength (1799+2*(schedP H x o).N))+1 by omega, power_succ]
    have : tSched H x * (XCO4 16 Bw Rr D o + GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N
        (schedP H x o).T) * power (2*squeezePower (schedP H x o)) =
        (tSched H x * power (2*squeezePower (schedP H x o))) * (XCO4 16 Bw Rr D o +
          GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T) := by grind
    rw [this, hts, Rat.one_mul]
    grind
  have b1 := lt_of_pow _ _ _ _ hE l1
  have b2 := lt_of_pow _ _ _ _ hE l2
  -- the first branch: `N² T² ≤ 2^(2LN+2LT)`
  have hden : power (1834+2*compressionBits (schedP H x o).H)*((((schedP H x o).N:Rat)*((schedP H x o).N:Rat))*
      (((schedP H x o).T:Rat)*((schedP H x o).T:Rat))) ≤ power (1834+2*compressionBits (schedP H x o).H+
        2*bitLength (schedP H x o).N+2*bitLength (schedP H x o).T) := by
    have hN' := le_of_add_one_le _ _ hNr
    have hT' := le_of_add_one_le _ _ hTr
    have pn := pb_mul (pb_of_le (a := ((schedP H x o).N:Rat)) Rat.natCast_nonneg hN')
      (pb_of_le (a := ((schedP H x o).N:Rat)) Rat.natCast_nonneg hN')
    have pt := pb_mul (pb_of_le (a := ((schedP H x o).T:Rat)) Rat.natCast_nonneg hT')
      (pb_of_le (a := ((schedP H x o).T:Rat)) Rat.natCast_nonneg hT')
    have := pb_mul (pb_pow (1834+2*compressionBits (schedP H x o).H)) (pb_mul pn pt)
    exact (pb_mono (1834+2*compressionBits (schedP H x o).H+
        2*bitLength (schedP H x o).N+2*bitLength (schedP H x o).T) this).2
  have hdpos : 0 < power (1834+2*compressionBits (schedP H x o).H)*((((schedP H x o).N:Rat)*((schedP H x o).N:Rat))*
      (((schedP H x o).T:Rat)*((schedP H x o).T:Rat))) := by
    have hn : (0:Rat) < ((schedP H x o).N : Rat) := by exact_mod_cast hN0
    have ht : (0:Rat) < ((schedP H x o).T : Rat) := by exact_mod_cast hT0
    exact Rat.mul_pos (power_pos _) (Rat.mul_pos (Rat.mul_pos hn hn) (Rat.mul_pos ht ht))
  have c1 := one_div_anti _ _ hdpos hden
  unfold deltaRef
  grind

/-- **Both thresholds for TT3's Corollary T**: `C5 < δ_ref` and `Γ < μ_*`. -/
theorem thresholds_con (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) (Bw Rr : Rat) (D : Nat)
    (hBw0 : 0 ≤ Bw) (hBw4 : Bw ≤ 4) (hRr0 : 0 ≤ Rr) (hRr16 : Rr ≤ 16)
    (hDL : D<2^bitLength (1799+2*(schedP H x o).N)) :
    Fib.CT.C5 H x o Bw Rr D < deltaRef (rowGapExponent (schedP H x o).H) (compressionBits (schedP H x o).H)
      (schedP H x o).H (schedP H x o).N (schedP H x o).T ∧
    Fib.CT.G H x o < FwdN.muStar (rowGapExponent (schedP H x o).H) (compressionBits (schedP H x o).H)
      (schedP H x o).N (schedP H x o).T := by
  refine ⟨c5_lt_deltaRef H x src hx o hr Bw Rr D hBw0 hBw4 hRr0 hRr16 hDL, ?_⟩
  obtain ⟨_, hTt, hNl, _, hNpos, _, _, hTpos, _⟩ :=
    Con.source_link x src hx (compressionBits (H x)) (1/power (reliefExponent (H x))) o hr
  have hN0 : 0<(schedP H x o).N := by show 0<Interface.srcN x; omega
  have hT0 : 0<(schedP H x o).T := by show 0<Interface.srcT x; omega
  exact FwdN.gamma_lt_muStar_sched (schedP H x o) rfl _ _ hN0 hT0

end ConvexUnfolding.SectionI.Fib.FwdD
