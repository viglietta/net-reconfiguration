module

public import ConvexUnfolding.Nets.TheoremT.Row2
public import ConvexUnfolding.Nets.Heights.Schedule

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The `A`-free schedule row `hrow1` is discharged: `corT_con_body5`

Module `ConvexUnfolding.Nets.TheoremT.Row1`, namespace `ConvexUnfolding.SectionI.TheoremT`.

**What is proved.**
* `PB q e` (`0 ≤ q ≤ 2^e`) with the closure rules `pb_add` (exponent `+1`), `pb_mul` (exponents add), `pb_mono`.
* `HetaC_16`, `WiC_16`, `ZcC_16`: the layout constants at `P = 16`, `Smin = 2^-(4C)`, `Dmin = 2^-(6C)` are
  `≤ 2^(27+14C)`, `2^(9+4C)`, `2^(10+4C)`.
* `row1_K`: `K1O4 16 Bw Rr D o ≤ 2^(231 + 100 Cp + 6 LF)` for `0 ≤ Bw ≤ 4`, `0 ≤ Rr ≤ 16`, `D + 1 ≤ 2^LF`.
* `row1_sched`: `231 + 100 Cp + 6 LF + 1 + gamma + LN + 2 LT ≤ 2k` for the **unchanged** schedule
  (`LF = bitLength (1799 + 2N)`), from `5·(2k) ≥ 4·(determinant row) + (guard row)`, `db ≥ 917 + LN + LT + cb`,
  `Cp ≤ Cv` and `LF ≤ LN + 12`. (`A ≥ 0` is all that is used of the determinant row's `A`.)
* **`corT_con_body5`**: `corT_con_body4` with `hK1`, `hrow1` discharged. All numerical schedule conditions of
  Corollary T for CON's body are now proved; the remaining hypotheses are reference-level and combinatorial.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC ConvexUnfolding.SectionI.PropW

/-! ## Power-of-two bounds -/

/-- `0 ≤ q ≤ 2^e`. -/
def PB (q : Rat) (e : Nat) : Prop := 0 ≤ q ∧ q ≤ power e

theorem pb_mono {a : Rat} {e : Nat} (e' : Nat) (h : PB a e) (he : e ≤ e' := by omega) : PB a e' :=
  ⟨h.1, Rat.le_trans h.2 (power_mono e e' he)⟩

theorem pb_add {a b : Rat} {e1 e2 : Nat} (e : Nat) (ha : PB a e1) (hb : PB b e2) (h1 : e1 ≤ e := by omega)
    (h2 : e2 ≤ e := by omega) : PB (a+b) (e+1) := by
  have x := (pb_mono e ha h1).2
  have y := (pb_mono e hb h2).2
  have := ha.1; have := hb.1
  refine ⟨by grind, ?_⟩
  rw [power_succ]; grind

theorem pb_mul {a b : Rat} {e1 e2 : Nat} (ha : PB a e1) (hb : PB b e2) : PB (a*b) (e1+e2) := by
  refine ⟨Rat.mul_nonneg ha.1 hb.1, ?_⟩
  rw [power_add]
  have m1 := Rat.mul_le_mul_of_nonneg_left hb.2 ha.1
  have m2 := Rat.mul_le_mul_of_nonneg_right ha.2 (Rat.le_of_lt (power_pos e2))
  exact Rat.le_trans m1 m2

theorem pb_pow (e : Nat) : PB (power e) e := ⟨power_nonneg e, Rat.le_refl⟩

theorem pb_of_le {a : Rat} {e : Nat} (h0 : 0 ≤ a) (h : a ≤ power e) : PB a e := ⟨h0, h⟩

theorem pb_one : PB 1 0 := ⟨by decide, by rw [power_zero]; exact Rat.le_refl⟩
theorem pb_2 : PB 2 1 := ⟨by decide, by have : power 1=2 := by decide
                                        rw [this]; exact Rat.le_refl⟩
theorem pb_4 : PB 4 2 := ⟨by decide, by have : power 2=4 := by decide
                                        rw [this]; exact Rat.le_refl⟩
theorem pb_16 : PB 16 4 := ⟨by decide, by have : power 4=16 := by decide
                                          rw [this]; exact Rat.le_refl⟩

/-! ## The layout constants at `P = 16` -/

theorem WiC_16 (C : Nat) : PB (WiC 16 (1/power (4*C))) (9+4*C) := by
  unfold WiC; rw [div_one_div]
  have e : (2*(16*16):Rat)=power 9 := by rw [show power 9=512 by decide]; grind
  rw [e]; exact pb_mul (pb_pow 9) (pb_pow _)

theorem ZcC_16 (C : Nat) : PB (ZcC 16 (1/power (4*C))) (10+4*C) := by
  have h := WiC_16 C
  unfold WiC at h; unfold ZcC
  exact pb_mono _ (pb_add (9+4*C) pb_one h)

theorem HetaC_eq (x y : Rat) (hx : 0<x) (hy : 0<y) :
    HetaC 16 (1/x) (1/y)=power 17*(x*x)+(power 25*y+power 16)*(x*x) := by
  have e17 : power 17=131072 := by decide
  have e25 : power 25=33554432 := by decide
  have e16 : power 16=65536 := by decide
  rw [e17, e25, e16]
  unfold HetaC
  have hx0 : x ≠ 0 := by grind
  have hy0 : y ≠ 0 := by grind
  have a : (1/x*(1/x))=1/(x*x) := by grind
  have b : ∀ q : Rat, q/(1/(x*x))=q*(x*x) := fun q => div_one_div q (x*x)
  have c : ∀ q : Rat, q/(2*(1/y))=q*y/2 := by intro q; grind
  rw [a, b, b, c]
  grind

theorem HetaC_16 (C : Nat) : PB (HetaC 16 (1/power (4*C)) (1/power (6*C))) (27+14*C) := by
  rw [HetaC_eq _ _ (power_pos _) (power_pos _)]
  have xx := pb_mul (pb_pow (4*C)) (pb_pow (4*C))
  have t1 := pb_mul (pb_pow 17) xx
  have t2 := pb_mul (pb_add (25+6*C) (pb_mul (pb_pow 25) (pb_pow (6*C))) (pb_pow 16)) xx
  exact pb_mono _ (pb_add (26+14*C) t1 t2)

/-! ## The `t`-coefficient `K1` -/

/-- **`hK1` at the box `P = 16`.** -/
theorem row1_K (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat) (D LF : Nat) (hBw0 : 0 ≤ Bw) (hBw4 : Bw ≤ 4)
    (hRr0 : 0 ≤ Rr) (hRr : Rr ≤ 16) (hD : (D : Rat)+1 ≤ power LF) :
    K1O4 16 Bw Rr D o ≤ power (231+100*Con.Cp o+6*LF) := by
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
  have e1 : K1O4 16 Bw Rr D o=K1G 16 Bw Rr D (1/power (4*Con.Cp o)) (1/power (6*Con.Cp o)) := rfl
  rw [e1]
  unfold K1G K1C eTC eRC qB VbC
  generalize WiC 16 (1/power (4*Con.Cp o))=Wi at *
  generalize ZcC 16 (1/power (4*Con.Cp o))=Zc at *
  generalize HetaC 16 (1/power (4*Con.Cp o)) (1/power (6*Con.Cp o))=Hη at *
  generalize (D : Rat)=d at *
  generalize Con.Cp o=C at *
  -- building blocks
  have hZ := pb_mul hWi hH                                        -- 36+18C
  have hZW := pb_add (36+18*C) hZ hWi                             -- 37+18C
  have hq := pb_mul hd hZW                                        -- LF+37+18C
  have hqq := pb_mul hq hq
  have h2Zc16 := pb_mul (pb_mul pb_2 hZc) pb_16                   -- 15+4C
  have ht1 := pb_mul h2Zc16 hqq
  have hH1 := pb_add (27+14*C) hH pb_one                          -- 28+14C
  have ha := pb_mul pb_16 (pb_mul hd hZ)
  have hdW := pb_mul hd hWi
  have hb1 := pb_add (2*LF+74+36*C) hqq hdW
  have hb := pb_mul (pb_mul pb_2 pb_16) hb1
  have hab := pb_add (80+36*C+2*LF) ha hb
  have ht2 := pb_mul hH1 hab
  have hin := pb_add (109+50*C+2*LF) ht1 ht2
  have heT := pb_mul hd1 hin
  have heR := pb_mul hd1 (pb_add (24+8*C+LF) (pb_mul h2Zc16 hdW) pb_16)
  have he := pb_add (110+50*C+3*LF) heT heR
  have hVb := pb_mul hd1 (pb_add (50+22*C+LF) (pb_mul hZc (pb_mul pb_16 (pb_mul hd hZ))) (pb_mul hH pb_16))
  have h2B := pb_mul pb_2 hBw
  have hA1 := pb_mul h2B hVb
  have hA0 := pb_mul h2B hR
  have T1 := pb_mul hA1 hA1
  have T2 := pb_mul (pb_mul h2B he) (pb_add (54+22*C+2*LF) hA1 hA1)
  have T3 := pb_mul (pb_mul (pb_mul pb_4 hBw) hBw) (pb_mul he he)
  have T4 := pb_mul (pb_mul h2B (pb_add 7 hA0 hA0)) heT
  have T5 := pb_mul hd (pb_mul hWi hH1)
  have S1 := pb_add (169+72*C+5*LF) T1 T2
  have S2 := pb_add (228+100*C+6*LF) S1 T3
  have S3 := pb_add (229+100*C+6*LF) S2 T4
  have S4 := pb_add (230+100*C+6*LF) S3 T5
  exact (pb_mono _ S4).2

/-! ## The schedule row -/

/-- `LF ≤ LN + 12`. -/
theorem LF_le_LN (N : Nat) : bitLength (1799+2*N) ≤ bitLength N+12 := by
  apply ReliefSelection.bitLength_le_of_lt
  have h := Fib.HSchedule.lt_two_pow_bitLength N
  have e : 2^(bitLength N+12)=2^(bitLength N)*4096 := by rw [Nat.pow_add]
  have h1 : 1 ≤ 2^(bitLength N) := Nat.one_le_two_pow
  rw [e]; omega

/-- **`hrow1` from the unchanged schedule.** -/
theorem row1_sched (H : Interface.W → Nat) (x : Interface.W) (o : SectionD.BinarySourceAssembly.Output) :
    231+100*Con.Cp o+6*bitLength (1799+2*(schedP H x o).N)+1+gammaExponent (schedP H x o)+
      bitLength (schedP H x o).N+2*bitLength (schedP H x o).T ≤ 2*squeezePower (schedP H x o) := by
  have hdet := (Fib.HSchedule.rows (schedP H x o) rfl).2.2.2.1
  have hg := every_requirement (schedP H x o) (guardRequirement (schedP H x o)) (by simp [requirements])
  have eg : guardRequirement (schedP H x o)=65806+296*Con.Cv o+bitLength (schedP H x o).T :=
    default_guardRequirement _ _ _ _ _ _ _
  have hdb : 917+bitLength (schedP H x o).N+bitLength (schedP H x o).T+compressionBits (schedP H x o).H ≤
      denominatorBits (schedP H x o) := by
    simp only [denominatorBits, schedP_Cp]
    exact Nat.le_max_left _ _
  have hdb3 := denominator_projected (schedP H x o) (Con.Cp o) (schedP_Cp H x o)
  have hcv := Con.Cp_le_Cv o
  have hlf := LF_le_LN (schedP H x o).N
  have eγ : gammaExponent (schedP H x o)=2400+4*compressionBits (schedP H x o).H+2 := rfl
  unfold determinantBits at hdet
  omega

/-! ## Corollary T with every numerical condition discharged -/

/-- **Corollary T for CON's body; all schedule rows discharged.** `corT_con_body4` with `hK1` and `hrow1`
proved (`row1_K`, `row1_sched`). -/
theorem corT_con_body5 (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3) (Lay Bod : Nat → Triangle Rat) (c0 : Point Rat)
    (Hgt : Nat → Fin 3 → Rat) (U : Nat → Fin 3 → Point Rat) (fac : Nat → LiteralStellarBirth.EFacet)
    (hF : 0<F) (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (htB : TreeGlued F parent left right Bod)
    (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hc0 : cmul c0 (hingeVec Bod 0)=hingeVec Lay 0) (hc0pos : 0<sq c0) (hh0 : 0<n1 (hingeVec Lay 0))
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i))
    (hU : FirstOrderField F parent left right Lay Hgt U)
    (hfac : ∀ i, i<F → fac i ∈ o.facets)
    (hzL : ∀ i, i<F → HasRatio (Lay i) (refZ fac i))
    (hzB : ∀ i, i<F → HasRatio (Bod i) (bodZ (tSched H x) fac i))
    (hhv : ∀ i, i<F → hingeVec Lay i=PropW.faceU ((fac i).value 0))
    (hHa : ∀ i, i<F → PropW.faceA ((fac i).value 0)=Hgt i 1-Hgt i 0 ∧ PropW.faceB ((fac i).value 0)=Hgt i 2-Hgt i 0)
    (hpos : ∀ i, i<F → 0<det (PropW.faceU ((fac i).value 0)) (PropW.faceV ((fac i).value 0)))
    (hu : ∀ i, i<F → n1 (PropW.faceU ((fac i).value 0)) ≤ 16) (hv : ∀ i, i<F → n1 (PropW.faceV ((fac i).value 0)) ≤ 16)
    (ha : ∀ i, i<F → (PropW.faceA ((fac i).value 0)).abs ≤ 16) (hb : ∀ i, i<F → (PropW.faceB ((fac i).value 0)).abs ≤ 16)
    (Rr Bw : Rat) (D : Nat) (hBw : 0 ≤ Bw) (hBw4 : Bw ≤ 4) (hRr16 : Rr ≤ 16)
    (hD : ∀ i, i<F → (anc parent i i).length ≤ D)
    (hDL : D<2^bitLength (1799+2*(schedP H x o).N))
    (hRad : ∀ i, i<F → n1 (Lay i).a ≤ Rr ∧ n1 (Lay i).b ≤ Rr ∧ n1 (Lay i).c ≤ Rr) :
    CorTF F Bod Lay U (AdmW Bw)
      (tSched H x*(XCO4 16 Bw Rr D o+GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T))
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T) := by
  have hRr0 : 0 ≤ Rr := Rat.le_trans (n1_nonneg _) (hRad 0 hF).1
  exact corT_con_body4 H x src hx o hr F parent left right Lay Bod c0 Hgt U fac hF hp htL htB hnd hc0 hc0pos hh0 hHg hU
    hfac hzL hzB hhv hHa hpos hu hv ha hb Rr Bw D hBw hBw4 hRr16 hD hDL hRad
    (231+100*Con.Cp o+6*bitLength (1799+2*(schedP H x o).N))
    (row1_K o Bw Rr D _ hBw hBw4 hRr0 hRr16 (depth_power D _ hDL)) (row1_sched H x o)

end ConvexUnfolding.SectionI.TheoremT
