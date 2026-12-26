module

public import ConvexUnfolding.Nets.TheoremT.Body6

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Schedule rows for radius at most 16 times the face bound
The first numerical exponent is unchanged. The second acquires one LF factor,
which still fits the unchanged determinant schedule row.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI

theorem row1_K7 (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat) (D LF : Nat) (hBw0 : 0 ≤ Bw) (hBw4 : Bw ≤ 4)
    (hRr0 : 0 ≤ Rr) (hRr : Rr ≤ 16*power LF) (hD : (D : Rat)+1 ≤ power LF) :
    K1O4 16 Bw Rr D o ≤ power (231+100*Con.Cp o+6*LF) := by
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
  have T4 := pb_mul (pb_mul h2B (pb_add (LF+7) hA0 hA0)) heT
  have T5 := pb_mul hd (pb_mul hWi hH1)
  have S1 := pb_add (169+72*C+5*LF) T1 T2
  have S2 := pb_add (228+100*C+6*LF) S1 T3
  have S3 := pb_add (229+100*C+6*LF) S2 T4
  have S4 := pb_add (230+100*C+6*LF) S3 T5
  exact (pb_mono _ S4).2


theorem K2O4_radius_scale (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat)
    (D LF : Nat) (hBw0 : 0 ≤ Bw) (hRr : Rr ≤ 16*power LF) :
    K2O4 16 Bw Rr D o+1 ≤ power LF*(K2O4 16 Bw 16 D o+1) := by
  have hWi : 0 ≤ WiC 16 (SminC4 o) := (WiC_16 (Con.Cp o)).1
  have hZc : 0 ≤ ZcC 16 (SminC4 o) := (ZcC_16 (Con.Cp o)).1
  have hd : (0:Rat) ≤ (D:Rat) := Rat.natCast_nonneg
  have he : 0 ≤ eRC (WiC 16 (SminC4 o)) 16 (ZcC 16 (SminC4 o)) D := by
    unfold eRC
    have hm := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 2*ZcC 16 (SminC4 o) by grind)
      (show (0:Rat) ≤ 16 by decide)) (Rat.mul_nonneg hd hWi)
    exact Rat.mul_nonneg (by grind) (by grind)
  have hC : 0 ≤ 8*Bw*Bw*eRC (WiC 16 (SminC4 o)) 16 (ZcC 16 (SminC4 o)) D := by
    have hb := Rat.mul_nonneg hBw0 hBw0
    have := Rat.mul_nonneg hb he
    grind
  have hm := Rat.mul_le_mul_of_nonneg_right hRr hC
  have hL := power_one_le LF
  unfold K2O4 K2G K2C
  grind

theorem row2_K7 (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat) (D LF : Nat)
    (hBw0 : 0 ≤ Bw) (hBw4 : Bw ≤ 4) (hRr0 : 0 ≤ Rr) (hRr : Rr ≤ 16*power LF)
    (hD : (D : Rat)+1 ≤ power LF) :
    10*g3O4 16 o*(K2O4 16 Bw Rr D o+1) ≤ power (77+30*Con.Cp o+3*LF) := by
  have hbase := row2_K o Bw 16 D LF hBw0 hBw4 (by decide) (by decide) hD
  have hscale := K2O4_radius_scale o Bw Rr D LF hBw0 hRr
  have hg0 : 0 ≤ g3O4 16 o := g3Const_nonneg 16 _ _ (by decide) (SminC4_pos o)
    (by unfold DminC; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (power_pos _))
  have h1 := Rat.mul_le_mul_of_nonneg_left hscale (show 0 ≤ 10*g3O4 16 o by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_left hbase (power_nonneg LF)
  have he : power (77+30*Con.Cp o+3*LF)=power LF*power (77+30*Con.Cp o+2*LF) := by
    rw [← power_add]
    congr 1
    omega
  rw [he]
  grind

theorem row2_det7 (H : Interface.W → Nat) (x : Interface.W) (o : SectionD.BinarySourceAssembly.Output) :
    77+30*Con.Cp o+3*bitLength (1799+2*(schedP H x o).N) ≤ determinantBits (schedP H x o) := by
  have h := denominator_projected (schedP H x o) (Con.Cp o) (schedP_Cp H x o)
  unfold determinantBits
  omega

#print axioms row1_K7
#print axioms row2_K7
#print axioms row2_det7
end ConvexUnfolding.SectionJ.TheoremT
