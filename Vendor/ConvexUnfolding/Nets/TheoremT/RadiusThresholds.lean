module

public import ConvexUnfolding.Nets.TheoremT.Body7
public import ConvexUnfolding.Nets.Fibers.FwdDelta

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The forward thresholds at tree-sized radius
Extends FwdDelta's estimates from radius 16 to radius 16*2^LF. The inherited
threshold formula CT.C5 and the unchanged squeeze schedule are retained.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.FwdD

theorem xco4_le7 (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat) (D LF : Nat) (hBw0 : 0 ≤ Bw)
    (hBw4 : Bw ≤ 4) (hRr0 : 0 ≤ Rr) (hRr : Rr ≤ 16*power LF) (hD : (D : Rat)+1 ≤ power LF) :
    XCO4 16 Bw Rr D o ≤ power (62+22*Con.Cp o+3*LF) := by
  have hWi := WiC_16 (Con.Cp o)
  have hZc := ZcC_16 (Con.Cp o)
  have hH := HetaC_16 (Con.Cp o)
  have hBw : PB Bw 2 := ⟨hBw0, by have : power 2=4 := by decide
                                  rw [this]; exact hBw4⟩
  have hR : PB Rr (LF+4) := ⟨hRr0, by
    rw [power_add, show power 4=16 by decide]
    grind⟩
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
  exact (pb_mono _ (pb_add (3*LF+61+22*C) hp1 hp2)).2

/-- The two exponent lines of `C5 < δ_ref`, from the unchanged schedule. -/
theorem exp_lines7 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) :
    63+22*Con.Cp o+3*bitLength (1799+2*(schedP H x o).N)+(1834+2*compressionBits (schedP H x o).H+
        2*bitLength (schedP H x o).N+2*bitLength (schedP H x o).T) < 2*squeezePower (schedP H x o) ∧
    63+22*Con.Cp o+3*bitLength (1799+2*(schedP H x o).N)+(rowGapExponent (schedP H x o).H+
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

theorem c7_lt_deltaRef (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) (Bw Rr : Rat) (D : Nat)
    (hBw0 : 0 ≤ Bw) (hBw4 : Bw ≤ 4) (hRr0 : 0 ≤ Rr) (hRr16 : Rr ≤ 16*power (bitLength (1799+2*(schedP H x o).N)))
    (hDL : D<2^bitLength (1799+2*(schedP H x o).N)) :
    Fib.CT.C5 H x o Bw Rr D < deltaRef (rowGapExponent (schedP H x o).H) (compressionBits (schedP H x o).H)
      (schedP H x o).H (schedP H x o).N (schedP H x o).T := by
  obtain ⟨_, hTt, hNl, _, hNpos, _, _, hTpos, _⟩ :=
    Con.source_link x src hx (compressionBits (H x)) (1/power (reliefExponent (H x))) o hr
  have hN0 : 0<(schedP H x o).N := by show 0<Interface.srcN x; omega
  have hT0 : 0<(schedP H x o).T := by show 0<Interface.srcT x; omega
  have hkk : (Con.schedule H x).k=squeezePower (schedP H x o) := Con.schedule_k H x o hr
  have hX := xco4_le7 o Bw Rr D _ hBw0 hBw4 hRr0 hRr16 (depth_power D _ hDL)
  have hΓ1 := gammaFHT_le_one (gammaExponent (schedP H x o)) _ _ hN0 hT0
  have hNr : ((schedP H x o).N : Rat)+1 ≤ power (bitLength (schedP H x o).N) :=
    depth_power _ _ (Fib.HSchedule.lt_two_pow_bitLength _)
  have hTr : ((schedP H x o).T : Rat)+1 ≤ power (bitLength (schedP H x o).T) :=
    depth_power _ _ (Fib.HSchedule.lt_two_pow_bitLength _)
  obtain ⟨l1, l2⟩ := exp_lines7 H x o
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
  have hE1 := power_one_le (62+22*Con.Cp o+3*bitLength (1799+2*(schedP H x o).N))
  have hE : Fib.CT.C5 H x o Bw Rr D * power (2*squeezePower (schedP H x o)) ≤
      power (63+22*Con.Cp o+3*bitLength (1799+2*(schedP H x o).N)) := by
    unfold Fib.CT.C5 Fib.CT.G
    rw [show 63+22*Con.Cp o+3*bitLength (1799+2*(schedP H x o).N) =
      (62+22*Con.Cp o+3*bitLength (1799+2*(schedP H x o).N))+1 by omega, power_succ]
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
theorem thresholds_con7 (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) (Bw Rr : Rat) (D : Nat)
    (hBw0 : 0 ≤ Bw) (hBw4 : Bw ≤ 4) (hRr0 : 0 ≤ Rr) (hRr16 : Rr ≤ 16*power (bitLength (1799+2*(schedP H x o).N)))
    (hDL : D<2^bitLength (1799+2*(schedP H x o).N)) :
    Fib.CT.C5 H x o Bw Rr D < deltaRef (rowGapExponent (schedP H x o).H) (compressionBits (schedP H x o).H)
      (schedP H x o).H (schedP H x o).N (schedP H x o).T ∧
    Fib.CT.G H x o < FwdN.muStar (rowGapExponent (schedP H x o).H) (compressionBits (schedP H x o).H)
      (schedP H x o).N (schedP H x o).T := by
  refine ⟨c7_lt_deltaRef H x src hx o hr Bw Rr D hBw0 hBw4 hRr0 hRr16 hDL, ?_⟩
  obtain ⟨_, hTt, hNl, _, hNpos, _, _, hTpos, _⟩ :=
    Con.source_link x src hx (compressionBits (H x)) (1/power (reliefExponent (H x))) o hr
  have hN0 : 0<(schedP H x o).N := by show 0<Interface.srcN x; omega
  have hT0 : 0<(schedP H x o).T := by show 0<Interface.srcT x; omega
  exact FwdN.gamma_lt_muStar_sched (schedP H x o) rfl _ _ hN0 hT0


#print axioms xco4_le7
#print axioms exp_lines7
#print axioms c7_lt_deltaRef
#print axioms thresholds_con7
end ConvexUnfolding.SectionJ.TheoremT
