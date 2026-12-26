module

public import ConvexUnfolding.Nets.TheoremT.Discharge3

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The binding schedule row `hrow2` is discharged: `corT_con_body4`

Module `ConvexUnfolding.Nets.TheoremT.Row2`, namespace `ConvexUnfolding.SectionI.TheoremT`.

**What is proved.**
* `g3_16_le`: `g3Const 16 (2^-(4C)) (2^-(6C)) ≤ 2^38 · 2^(22 C)` (W3's G3 constant at the box `P = 16`).
* `K2G_16_le`: for `0 ≤ Bw ≤ 4`, `0 ≤ Rr ≤ 16`, `D + 1 ≤ 2^LF`:
  `K2G 16 Bw Rr D (2^-(4C)) + 1 ≤ 2^35 · 2^(2 LF) · 2^(8 C)`.
* `row2_K`: `10 · g3O4 16 o · (K2O4 16 Bw Rr D o + 1) ≤ 2^(77 + 30 Cp + 2 LF)` (the hypothesis `hK2` of
  `corT_con_body3` with `M2 = 77 + 30 Cp + 2 LF`).
* `row2_det`: `77 + 30 Cp + 2 LF ≤ determinantBits (schedP H x o)` for `LF = bitLength (1799 + 2N)`, from
  the **unchanged** schedule: `ell = 100 + 4 LF + 10 db` and `db ≥ 3 Cp` (`denominator_projected`).
  The `Cp`-degrees match exactly (`30 = 30`); the slack is `23 + 2 LF` bits.
* **`corT_con_body4`**: `corT_con_body3` at `P = 16` with `hK2`, `hrow2` discharged; new hypotheses only
  `Bw ≤ 4`, `Rr ≤ 16` and the depth bound `D < 2^LF`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC ConvexUnfolding.SectionI.PropW

theorem one_div_one_div (x : Rat) : 1/(1/x)=x := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul, Rat.inv_inv]

theorem div_one_div (a x : Rat) : a/(1/x)=a*x := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.inv_inv]

/-- Monomial domination: with `1 ≤ x ≤ y`, every monomial of `g3` is at most `y³x`. -/
theorem g3_monomials (x y : Rat) (hx : 1 ≤ x) (hxy : x ≤ y) :
    x ≤ y*y*y*x ∧ x*x ≤ y*y*y*x ∧ x*x*x ≤ y*y*y*x ∧ y*x ≤ y*y*y*x ∧ y*x*x*x ≤ y*y*y*x := by
  have hx0 : 0 ≤ x := by grind
  have hy1 : 1 ≤ y := by grind
  have hy0 : 0 ≤ y := by grind
  have hyy : y ≤ y*y := by have := Rat.mul_le_mul_of_nonneg_left hy1 hy0; grind
  have hyyy : y*y ≤ y*y*y := by have := Rat.mul_le_mul_of_nonneg_left hy1 (Rat.mul_nonneg hy0 hy0); grind
  have hxx : x*x ≤ y*y := by
    have a := Rat.mul_le_mul_of_nonneg_left hxy hx0
    have b := Rat.mul_le_mul_of_nonneg_right hxy hy0
    grind
  have m1 := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ y*y*y by grind) hx0
  have m2 := Rat.mul_le_mul_of_nonneg_right (show x ≤ y*y*y by grind) hx0
  have m3 := Rat.mul_le_mul_of_nonneg_right (show x*x ≤ y*y*y by grind) hx0
  have m4 := Rat.mul_le_mul_of_nonneg_right (show y ≤ y*y*y by grind) hx0
  have m5 := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hxx hy0) hx0
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

theorem power_38 : power 38=274877906944 := by decide
theorem power_35 : power 35=34359738368 := by decide

/-- **W3's G3 constant at the box `P = 16`.** -/
theorem g3_16_le (C : Nat) :
    PropW.g3Const 16 (1/power (4*C)) (1/power (6*C)) ≤ power 38*(power (6*C)*power (6*C)*power (6*C)*power (4*C)) := by
  have hx := power_one_le (4*C)
  have hxy := power_mono (4*C) (6*C) (by omega)
  unfold PropW.g3Const PropW.divConst PropW.g3cD PropW.g3cQ PropW.g3mQ
  rw [one_div_one_div, one_div_one_div, power_38]
  generalize power (4*C)=x at *
  generalize power (6*C)=y at *
  obtain ⟨m1, m2, m3, m4, m5⟩ := g3_monomials x y hx hxy
  have hx0 : 0 ≤ x := by grind
  have hy0 : 0 ≤ y := by grind
  have p1 := Rat.mul_nonneg hy0 hx0
  have p2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hy0 hy0) hy0) hx0
  have p3 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hy0 hx0) hx0) hx0
  have p4 := Rat.mul_nonneg hx0 hx0
  have p5 := Rat.mul_nonneg p4 hx0
  grind

/-- **The `ρ`-coefficient at the box `P = 16`.** -/
theorem K2G_16_le (Bw Rr : Rat) (D LF C : Nat) (hBw0 : 0 ≤ Bw) (hBw4 : Bw ≤ 4) (hRr : Rr ≤ 16)
    (hD : (D : Rat)+1 ≤ power LF) :
    K2G 16 Bw Rr D (1/power (4*C))+1 ≤ power 35*((power LF*power LF)*(power (4*C)*power (4*C))) := by
  have hx := power_one_le (4*C)
  have hL := power_one_le LF
  unfold K2G K2C eRC WiC ZcC
  rw [div_one_div, power_35]
  generalize power (4*C)=x at *
  generalize power LF=L at *
  generalize hd : (D : Rat)=d at *
  have hd0 : 0 ≤ d := by rw [← hd]; exact Rat.natCast_nonneg
  have hx0 : 0 ≤ x := by grind
  have hL0 : 0 ≤ L := by grind
  have hdL : d ≤ L := by grind
  have hxx : x ≤ x*x := by have := Rat.mul_le_mul_of_nonneg_left hx hx0; grind
  -- the inner factor
  have i1 : d*x ≤ L*(x*x) := by
    have a := Rat.mul_le_mul_of_nonneg_right hdL hx0
    have b := Rat.mul_le_mul_of_nonneg_left hxx hL0
    grind
  have i2 : d*(x*x) ≤ L*(x*x) := Rat.mul_le_mul_of_nonneg_right hdL (Rat.mul_nonneg hx0 hx0)
  have i3 : 1 ≤ L*(x*x) := by
    have a := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ x*x by grind) hL0
    grind
  have hin0 : 0 ≤ 2*(1+2*(16*16)*x)*16*(d*(2*(16*16)*x))+16 := by
    have := Rat.mul_nonneg hd0 hx0; have := Rat.mul_nonneg hd0 (Rat.mul_nonneg hx0 hx0); grind
  have hin : 2*(1+2*(16*16)*x)*16*(d*(2*(16*16)*x))+16 ≤ 8405008*(L*(x*x)) := by grind
  have hE := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show d+1 ≤ L by grind) hin0)
    (Rat.mul_le_mul_of_nonneg_left hin hL0)
  have hE0 : 0 ≤ (d+1)*(2*(1+2*(16*16)*x)*16*(d*(2*(16*16)*x))+16) := Rat.mul_nonneg (by grind) hin0
  -- the weight factor
  have hBB : Bw*Bw ≤ 16 := by
    have := Rat.mul_le_mul_of_nonneg_left hBw4 hBw0
    have := Rat.mul_le_mul_of_nonneg_right hBw4 (show (0:Rat) ≤ 4 by decide)
    grind
  have hBBR : Bw*Bw*Rr ≤ 256 := by
    have := Rat.mul_le_mul_of_nonneg_left hRr (Rat.mul_nonneg hBw0 hBw0)
    have := Rat.mul_le_mul_of_nonneg_right hBB (show (0:Rat) ≤ 16 by decide)
    grind
  have hW := Rat.mul_le_mul_of_nonneg_right hBBR hE0
  have hW2 := Rat.mul_le_mul_of_nonneg_left hE (show (0:Rat) ≤ 256 by decide)
  have hLx : 1 ≤ L*L*(x*x) := by
    have a := Rat.mul_le_mul_of_nonneg_left i3 hL0
    have b := Rat.mul_le_mul_of_nonneg_left hx hx0
    grind
  have e : 2*Bw*(2*Bw*Rr+2*Bw*Rr)*((d+1)*(2*(1+2*(16*16)*x)*16*(d*(2*(16*16)*x))+16))=
      8*(Bw*Bw*Rr*((d+1)*(2*(1+2*(16*16)*x)*16*(d*(2*(16*16)*x))+16))) := by grind
  rw [e]
  grind

theorem schedP_Cp (H : Interface.W → Nat) (x : Interface.W) (o : SectionD.BinarySourceAssembly.Output) :
    (schedP H x o).Cp=some (Con.Cp o) := rfl

/-- `hK2` of `corT_con_body3` at `P = 16`, with `M2 = 77 + 30 Cp + 2 LF`. -/
theorem row2_K (o : SectionD.BinarySourceAssembly.Output) (Bw Rr : Rat) (D LF : Nat) (hBw0 : 0 ≤ Bw) (hBw4 : Bw ≤ 4)
    (hRr0 : 0 ≤ Rr) (hRr : Rr ≤ 16) (hD : (D : Rat)+1 ≤ power LF) :
    10*g3O4 16 o*(K2O4 16 Bw Rr D o+1) ≤ power (77+30*Con.Cp o+2*LF) := by
  have hg := g3_16_le (Con.Cp o)
  have hk := K2G_16_le Bw Rr D LF (Con.Cp o) hBw0 hBw4 hRr hD
  have hg0 : 0 ≤ g3O4 16 o := g3Const_nonneg 16 _ _ (by decide) (SminC4_pos o)
    (by unfold DminC; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (power_pos _))
  have hk0 : 0 ≤ K2O4 16 Bw Rr D o+1 := by
    have := power_nonneg 35; have := power_nonneg LF; have := power_nonneg (4*Con.Cp o)
    unfold K2O4 K2G K2C eRC WiC ZcC SminC4
    rw [div_one_div]
    have hx := power_nonneg (4*Con.Cp o)
    generalize power (4*Con.Cp o)=x at *
    have hd0 : (0:Rat) ≤ (D : Rat) := Rat.natCast_nonneg
    generalize (D : Rat)=d at *
    have := Rat.mul_nonneg hBw0 hBw0
    have := Rat.mul_nonneg (Rat.mul_nonneg hBw0 hBw0) hRr0
    have := Rat.mul_nonneg hd0 hx
    have := Rat.mul_nonneg hd0 (Rat.mul_nonneg hx hx)
    have hin : 0 ≤ (d+1)*(2*(1+2*(16*16)*x)*16*(d*(2*(16*16)*x))+16) :=
      Rat.mul_nonneg (by grind) (by grind)
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg hBw0 hBw0) hRr0) hin
    have e : 2*Bw*(2*Bw*Rr+2*Bw*Rr)*((d+1)*(2*(1+2*(16*16)*x)*16*(d*(2*(16*16)*x))+16))=
      8*(Bw*Bw*Rr*((d+1)*(2*(1+2*(16*16)*x)*16*(d*(2*(16*16)*x))+16))) := by grind
    rw [e]; grind
  have e1 : g3O4 16 o=PropW.g3Const 16 (1/power (4*Con.Cp o)) (1/power (6*Con.Cp o)) := rfl
  have e2 : K2O4 16 Bw Rr D o=K2G 16 Bw Rr D (1/power (4*Con.Cp o)) := rfl
  rw [e1] at hg0 ⊢; rw [e2] at hk0 ⊢
  have m1 := Rat.mul_le_mul_of_nonneg_left hk hg0
  have hb0 : 0 ≤ power 35*((power LF*power LF)*(power (4*Con.Cp o)*power (4*Con.Cp o))) := by
    have := power_nonneg 35; have := power_nonneg LF; have := power_nonneg (4*Con.Cp o)
    exact Rat.mul_nonneg (power_nonneg 35) (Rat.mul_nonneg (Rat.mul_nonneg (power_nonneg _) (power_nonneg _))
      (Rat.mul_nonneg (power_nonneg _) (power_nonneg _)))
  have m2 := Rat.mul_le_mul_of_nonneg_right hg hb0
  have ep : power (77+30*Con.Cp o+2*LF)=power 4*(power 38*(power (6*Con.Cp o)*power (6*Con.Cp o)*
      power (6*Con.Cp o)*power (4*Con.Cp o))*(power 35*((power LF*power LF)*(power (4*Con.Cp o)*power (4*Con.Cp o))))) := by
    rw [show 77+30*Con.Cp o+2*LF=4+((38+(6*Con.Cp o+6*Con.Cp o+6*Con.Cp o+4*Con.Cp o))+
      (35+((LF+LF)+(4*Con.Cp o+4*Con.Cp o)))) by omega]
    simp only [power_add]
  rw [ep]
  have h4 : power 4=16 := by decide
  rw [h4]
  have := Rat.mul_nonneg hg0 hk0
  grind

/-- `hrow2` from the unchanged schedule: `77 + 30 Cp + 2 LF ≤ ell = 100 + 4 LF + 10 db`, `db ≥ 3 Cp`. -/
theorem row2_det (H : Interface.W → Nat) (x : Interface.W) (o : SectionD.BinarySourceAssembly.Output) :
    77+30*Con.Cp o+2*bitLength (1799+2*(schedP H x o).N) ≤ determinantBits (schedP H x o) := by
  have h := denominator_projected (schedP H x o) (Con.Cp o) (schedP_Cp H x o)
  unfold determinantBits
  omega

/-- The depth bound in rational form. -/
theorem depth_power (D LF : Nat) (h : D<2^LF) : (D : Rat)+1 ≤ power LF := by
  have h1 : D+1 ≤ 2^LF := h
  have h2 : ((D+1 : Nat) : Rat) ≤ ((2^LF : Nat) : Rat) := Rat.natCast_le_natCast.mpr h1
  rw [Val.natCast_two_pow, Rat.natCast_add] at h2
  exact h2

/-- **Corollary T for CON's body, binding row discharged.** `corT_con_body3` at the box `P = 16` with
`hK2` and `hrow2` proved (`row2_K`, `row2_det`). -/
theorem corT_con_body4 (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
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
    (hRad : ∀ i, i<F → n1 (Lay i).a ≤ Rr ∧ n1 (Lay i).b ≤ Rr ∧ n1 (Lay i).c ≤ Rr)
    (M1 : Nat) (hK1 : K1O4 16 Bw Rr D o ≤ power M1)
    (hrow1 : M1+1+gammaExponent (schedP H x o)+bitLength (schedP H x o).N+2*bitLength (schedP H x o).T ≤
      2*squeezePower (schedP H x o)) :
    CorTF F Bod Lay U (AdmW Bw)
      (tSched H x*(XCO4 16 Bw Rr D o+GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T))
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T) := by
  have hRr0 : 0 ≤ Rr := Rat.le_trans (n1_nonneg _) (hRad 0 hF).1
  have h960 : 60*(16:Rat) ≤ power 100 := by
    have h := power_mono 10 100 (by omega)
    have e : power 10=1024 := by decide
    grind
  exact corT_con_body3 H x src hx o hr F parent left right Lay Bod c0 Hgt U fac hF hp htL htB hnd hc0 hc0pos hh0 hHg hU
    hfac hzL hzB hhv hHa hpos 16 (by decide) h960 hu hv ha hb Rr Bw D hBw hD hRad M1
    (77+30*Con.Cp o+2*bitLength (1799+2*(schedP H x o).N)) hK1 hrow1
    (row2_K o Bw Rr D _ hBw hBw4 hRr0 hRr16 (depth_power D _ hDL)) (row2_det H x o)

end ConvexUnfolding.SectionI.TheoremT
