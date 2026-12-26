module

public import ConvexUnfolding.Nets.TheoremT.NumSplit

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Corollary T for CON's body with fewer hypotheses: `corT_con_body2`

Module `ConvexUnfolding.Nets.TheoremT.Discharge`, namespace `ConvexUnfolding.SectionI.TheoremT`.

**`corT_con_body2`** is `corT_con_body` (module `ConvexUnfolding.Nets.TheoremT.ConInst`, kept unchanged) with the following hypotheses
**discharged** (proved inside):

* W3's constants `Smin := 2^-(8 Cp)`, `Dmin := 2^-(6 Cp)` with `hS0, hS, hD0, hDm` — planar (R-bits) from the
  projected bits `Cp` (`ConvexUnfolding.Nets.TheoremT.RBits.facet_rbits`), given only the orientation `hpos : 0 < det(u_i, v_i)`;
* `hg3` (`g3Const_nonneg`); W3's smallness conditions `he1`, `hsm3` (from the schedule rows, `small_sched`,
  given `60·P ≤ 2^100`);
* the layout bounds `Wi, hWi, hw` (`wf_cinv_le` through W's `hinge_recurrence`), `Zc, hZc`, `Hη, hη`,
`Hh, hHh` (`Hh := P` via `hhv`), `hsmall`;
* the numerical conditions `hK, hMrow, hX` are **replaced** (the old pair `hK`+`hMrow` is unsatisfiable for large
  `A`, see `ConvexUnfolding.Nets.TheoremT.NumSplit`) by `hK1 : K1O ≤ 2^M1` with the `A`-free row `hrow1`, and
  `hK2 : 10·g3·(K2O+1) ≤ 2^M2` with `M2 ≤ ell` (`hrow2`); `hX` is dropped by the **fallback**: the Corollary T (i)
  threshold is `C = t·(XCO + Γ)` (instead of `2^(25+2LF)·t`); `corT_con_body2_fht` recovers the FHT form under
  `XCO + Γ ≤ 2^(25+2LF)`.

Remaining hypotheses: the identification of the tree with CON's facets and its layout (`hfac, hzL, hzB, hhv, hHa`,
`htL, htB, hnd, hHg, hc0, hc0pos, hh0, hU`), the footprint orientation `hpos`, the box `P` (`hu, hv, ha, hb`,
`60 P ≤ 2^100`), the layout radius `Rr`, depth `D`, weight mass `Bw`, and `hK1/hrow1`, `hK2/hrow2`.
`row1_of_det`, `row1_of_ref_guard` give `hrow1` from `M1 ≤ A + ell` or from `M1 ≤ 64000 + 296 Cv + 4L`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC ConvexUnfolding.SectionI.PropW

/-! ## Constants of CON's reference -/

/-- `Smin := 2^-(8 Cp)`. -/
def SminC (o : SectionD.BinarySourceAssembly.Output) : Rat := 1/power (8*Con.Cp o)
/-- `Dmin := 2^-(6 Cp)`. -/
def DminC (o : SectionD.BinarySourceAssembly.Output) : Rat := 1/power (6*Con.Cp o)
def WiO (P : Rat) (o : SectionD.BinarySourceAssembly.Output) : Rat := WiC P (SminC o)
def ZcO (P : Rat) (o : SectionD.BinarySourceAssembly.Output) : Rat := ZcC P (SminC o)
def HηO (P : Rat) (o : SectionD.BinarySourceAssembly.Output) : Rat := HetaC P (SminC o) (DminC o)
def g3O (P : Rat) (o : SectionD.BinarySourceAssembly.Output) : Rat := g3Const P (SminC o) (DminC o)
def VbO (P : Rat) (D : Nat) (o : SectionD.BinarySourceAssembly.Output) : Rat := VbC (WiO P o) P (ZcO P o) (HηO P o) D
/-- `t`-coefficient (Theorem T remainder / t), CON instance. -/
def K1O (P Bw Rr : Rat) (D : Nat) (o : SectionD.BinarySourceAssembly.Output) : Rat :=
  K1C (WiO P o*HηO P o) (WiO P o) P (ZcO P o) (HηO P o) Bw (2*Bw*Rr) (2*Bw*VbO P D o) (2*Bw*Rr) (2*Bw*VbO P D o) D
/-- `ρ`-coefficient, CON instance. -/
def K2O (P Bw Rr : Rat) (D : Nat) (o : SectionD.BinarySourceAssembly.Output) : Rat :=
  K2C (WiO P o) P (ZcO P o) Bw (2*Bw*Rr) (2*Bw*Rr) D
/-- First-order part of Corollary T (i), CON instance. -/
def XCO (P Bw Rr : Rat) (D : Nat) (o : SectionD.BinarySourceAssembly.Output) : Rat :=
  XC (WiO P o) P (ZcO P o) (HηO P o) Bw Rr D

theorem div_nonneg2 (a b : Rat) (ha : 0 ≤ a) (hb : 0<b) : 0 ≤ a/b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem divConst_nonneg (c d mX mX1 mY mY1 iy : Rat) (hc : 0 ≤ c) (hd : 0 ≤ d) (h1 : 0 ≤ mX) (h2 : 0 ≤ mX1)
    (h3 : 0 ≤ mY) (h4 : 0 ≤ mY1) (hi : 0 ≤ iy) : 0 ≤ divConst c d mX mX1 mY mY1 iy := by
  have a := Rat.mul_nonneg hc hi
  have b := Rat.mul_nonneg (Rat.mul_nonneg h1 hd) (Rat.mul_nonneg hi hi)
  have c' := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ mX1*mY+mX*mY1 by
    have := Rat.mul_nonneg h2 h3; have := Rat.mul_nonneg h1 h4; grind) (show 0 ≤ mY1+d by grind))
    (Rat.mul_nonneg (Rat.mul_nonneg hi hi) hi)
  unfold divConst; grind

theorem g3Const_nonneg (P Smin Dmin : Rat) (hP : 0 ≤ P) (hS : 0<Smin) (hD : 0<Dmin) :
    0 ≤ g3Const P Smin Dmin := by
  have iS := div_nonneg2 1 Smin (by decide) hS
  have iD := div_nonneg2 1 Dmin (by decide) hD
  have PP := Rat.mul_nonneg hP hP
  have cQ : 0 ≤ g3cQ P := by unfold g3cQ; have := Rat.mul_nonneg PP hP; grind
  have mQ : 0 ≤ g3mQ P := by unfold g3mQ; have := Rat.mul_nonneg PP PP; grind
  have cD : 0 ≤ g3cD P (1/Dmin) := by
    unfold g3cD
    have a := Rat.mul_nonneg cQ iD
    have b := div_nonneg2 _ 2 (Rat.mul_nonneg (Rat.mul_nonneg mQ (show 0 ≤ g3mQ P+g3cQ P by grind))
      (Rat.mul_nonneg (Rat.mul_nonneg iD iD) iD)) (by decide)
    grind
  have m2 : 0 ≤ g3mQ P*(1/Dmin)/2 := div_nonneg2 _ 2 (Rat.mul_nonneg mQ iD) (by decide)
  unfold g3Const
  have := divConst_nonneg (6*P) (6*P) (P*P) (P*P) (P*P) (P*P) (1/Smin) (by grind) (by grind) PP PP PP PP iS
  have := divConst_nonneg (g3cD P (1/Dmin)) (6*P) (P*P) (g3mQ P*(1/Dmin)/2) (P*P) (P*P) (1/Smin) cD (by grind)
    PP m2 PP PP iS
  grind

/-! ## Rows -/

theorem row1_of_det (H : Interface.W → Nat) (x : Interface.W) (o : SectionD.BinarySourceAssembly.Output) (M1 : Nat)
    (h : M1 ≤ (schedP H x o).A+determinantBits (schedP H x o)) :
    M1+1+gammaExponent (schedP H x o)+bitLength (schedP H x o).N+2*bitLength (schedP H x o).T ≤
      2*squeezePower (schedP H x o) := by
  have := (Fib.HSchedule.rows (schedP H x o) rfl).2.2.2.1
  omega

theorem row1_of_ref_guard (H : Interface.W → Nat) (x : Interface.W) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (M1 : Nat) (h : M1 ≤ 64000+296*Con.Cv o+4*compressionBits (H x)) :
    M1+1+gammaExponent (schedP H x o)+bitLength (schedP H x o).N+2*bitLength (schedP H x o).T ≤
      2*squeezePower (schedP H x o) := by
  have href := (Fib.HSchedule.rows (schedP H x o) rfl).2.2.2.2
  have hg := (Val.schedule_facts H x o hr).2
  rw [Con.schedule_k H x o hr] at hg
  have e1 : (schedP H x o).H=H x := rfl
  have e2 : gammaExponent (schedP H x o)=2400+4*compressionBits (H x)+2 := rfl
  rw [e1] at href
  rw [e2]
  have e3 : withDefaults (Interface.srcN x) (Interface.srcT x) (H x) o.certificate.error o.certificate.domain
      (Con.Cv o) (some (Con.Cp o))=schedP H x o := rfl
  rw [e3] at hg
  omega

/-! ## The theorem -/

/-- **Corollary T (FIB's `CorT` form) for CON's body, every `H`, with the reference constants discharged.** -/
theorem corT_con_body2 (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3) (Lay Bod : Nat → Triangle Rat) (c0 : Point Rat)
    (Hgt : Nat → Fin 3 → Rat) (U : Nat → Fin 3 → Point Rat) (fac : Nat → LiteralStellarBirth.EFacet)
    (hF : 0<F) (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (htB : TreeGlued F parent left right Bod)
    (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hc0 : cmul c0 (hingeVec Bod 0)=hingeVec Lay 0) (hc0pos : 0<sq c0) (hh0 : 0<n1 (hingeVec Lay 0))
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i))
    (hU : FirstOrderField F parent left right Lay Hgt U)
    -- identification of the tree's faces with CON's facets (labels and orientation)
    (hfac : ∀ i, i<F → fac i ∈ o.facets)
    (hzL : ∀ i, i<F → HasRatio (Lay i) (refZ fac i))
    (hzB : ∀ i, i<F → HasRatio (Bod i) (bodZ (tSched H x) fac i))
    (hhv : ∀ i, i<F → hingeVec Lay i=PropW.faceU ((fac i).value 0))
    (hHa : ∀ i, i<F → PropW.faceA ((fac i).value 0)=Hgt i 1-Hgt i 0 ∧ PropW.faceB ((fac i).value 0)=Hgt i 2-Hgt i 0)
    -- positive orientation of the reference footprints of the tree's faces
    (hpos : ∀ i, i<F → 0<det (PropW.faceU ((fac i).value 0)) (PropW.faceV ((fac i).value 0)))
    -- box (R-box)
    (P : Rat) (hP : 1 ≤ P) (hP100 : 60*P ≤ power 100)
    (hu : ∀ i, i<F → n1 (PropW.faceU ((fac i).value 0)) ≤ P) (hv : ∀ i, i<F → n1 (PropW.faceV ((fac i).value 0)) ≤ P)
    (ha : ∀ i, i<F → (PropW.faceA ((fac i).value 0)).abs ≤ P) (hb : ∀ i, i<F → (PropW.faceB ((fac i).value 0)).abs ≤ P)
    -- layout radius, depth, weights
    (Rr Bw : Rat) (D : Nat) (hBw : 0 ≤ Bw)
    (hD : ∀ i, i<F → (anc parent i i).length ≤ D)
    (hRad : ∀ i, i<F → n1 (Lay i).a ≤ Rr ∧ n1 (Lay i).b ≤ Rr ∧ n1 (Lay i).c ≤ Rr)
    -- t-free numerical conditions
    (M1 M2 : Nat) (hK1 : K1O P Bw Rr D o ≤ power M1)
    (hrow1 : M1+1+gammaExponent (schedP H x o)+bitLength (schedP H x o).N+2*bitLength (schedP H x o).T ≤
      2*squeezePower (schedP H x o))
    (hK2 : 10*g3O P o*(K2O P Bw Rr D o+1) ≤ power M2) (hrow2 : M2 ≤ determinantBits (schedP H x o)) :
    CorTF F Bod Lay U (AdmW Bw)
      (tSched H x*(XCO P Bw Rr D o+GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T))
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T) := by
  have hP0 : 0 ≤ P := by grind
  -- (R-bits)
  have hS0 : 0<SminC o := by unfold SminC; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (power_pos _)
  have hD0 : 0<DminC o := by unfold DminC; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (power_pos _)
  have hRB : ∀ i, i<F → DminC o ≤ det (PropW.faceU ((fac i).value 0)) (PropW.faceV ((fac i).value 0)) ∧
      SminC o ≤ sq (PropW.faceU ((fac i).value 0)) := by
    intro i hi
    have := facet_rbits H x src hx o hr (fac i) (hfac i hi) (hpos i hi)
    exact ⟨this.1, this.2⟩
  have hS : ∀ i, i<F → SminC o ≤ sq (PropW.faceU ((fac i).value 0)) := fun i hi => (hRB i hi).2
  have hDm : ∀ i, i<F → DminC o ≤ det (PropW.faceU ((fac i).value 0)) (PropW.faceV ((fac i).value 0)) :=
    fun i hi => (hRB i hi).1
  have hg3 : 0 ≤ g3O P o := g3Const_nonneg P _ _ hP0 hS0 hD0
  -- W3's smallness conditions from the schedule
  have hsf := Val.schedule_facts H x o hr
  have hsm := small_sched o.certificate.error (Con.schedule H x).k (Con.Cp o) P hsf.1
    (Nat.le_trans (Nat.mul_le_mul_left 296 (Con.Cp_le_Cv o)) hsf.2) hP0 hP100 (tSched H x) (PropW.squeeze_sq _)
  -- the G3 remainder (W3)
  have hσ : ∀ i, i<F → n1 (bodSigma (tSched H x) fac i) ≤
      s2C P (SminC o) (DminC o) o.certificate.error*(tSched H x*tSched H x) := by
    intro i hi
    have h3 := PropW.final_face_expansion_tt H x src hx o hr (fac i) (hfac i hi) P (SminC o) (DminC o) hP (hu i hi)
      (hv i hi) (ha i hi) (hb i hi) hS0 (hS i hi) hD0 (hDm i hi) hsm.1 (by have := hsm.2; unfold SminC; exact this)
    have e : PropW.g3Const P (SminC o) (DminC o)*(4*(power o.certificate.error*tSched H x*tSched H x)+
        tSched H x*tSched H x)=s2C P (SminC o) (DminC o) o.certificate.error*(tSched H x*tSched H x) := by
      unfold s2C; grind
    rw [← e]
    exact h3
  -- the scheduled parameter
  have htq : tSched H x=1/power (2*(Con.schedule H x).k) := PropW.squeeze_sq _
  have hpk := power_pos (2*(Con.schedule H x).k)
  have ht0 : 0<tSched H x := by
    rw [htq]; simp only [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hpk
  have ht1 : tSched H x ≤ 1 := by
    rw [htq]
    by_cases hc : 1/power (2*(Con.schedule H x).k) ≤ 1
    · exact hc
    · exfalso
      have := (Rat.lt_div_iff hpk).mp (show (1:Rat)<1/power (2*(Con.schedule H x).k) by grind)
      have := power_one_le (2*(Con.schedule H x).k)
      grind
  have hz' : ∀ i, i<F → bodZ (tSched H x) fac i=
      add (add (refZ fac i) (PropW.smul (tSched H x) (refEta fac i))) (bodSigma (tSched H x) fac i) :=
    fun i _ => sigma_split _ _ _ (tSched H x)
  -- the schedule rows and Γ
  have hk := Con.schedule_k H x o hr
  have hrows := Fib.HSchedule.rows (schedP H x o) rfl
  obtain ⟨_, hTt, hNl, _, hNpos, _, _, hTpos, _⟩ :=
    Con.source_link x src hx (compressionBits (H x)) (1/power (reliefExponent (H x))) o hr
  have hN0 : 0<(schedP H x o).N := by show 0<Interface.srcN x; omega
  have hT0 : 0<(schedP H x o).T := by show 0<Interface.srcT x; omega
  have hkk : (Con.schedule H x).k=squeezePower (schedP H x o) := hk
  generalize hT : tSched H x=t at *
  generalize hΓd : GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T=Γ at *
  have hΓ1 : Γ ≤ 1 := by rw [← hΓd]; exact gammaFHT_le_one _ _ _ hN0 hT0
  -- layout constants
  have hR : ∀ i, i<F → RatioEqs (refZ fac i) (refEta fac i) (hingeVec Lay i) (Hgt i 0) (Hgt i 1) (Hgt i 2) := by
    intro i hi
    have hs : sq (PropW.faceU ((fac i).value 0))≠0 := by have := hS i hi; grind
    have hd : det (PropW.faceU ((fac i).value 0)) (PropW.faceV ((fac i).value 0))≠0 := by have := hDm i hi; grind
    have h := etaOf_ratioEqs (PropW.faceU ((fac i).value 0)) (PropW.faceV ((fac i).value 0)) (Hgt i 0)
      (Hgt i 1-Hgt i 0) (Hgt i 2-Hgt i 0) hs hd
    have e1 : Hgt i 0+(Hgt i 1-Hgt i 0)=Hgt i 1 := by grind
    have e2 : Hgt i 0+(Hgt i 2-Hgt i 0)=Hgt i 2 := by grind
    rw [e1, e2] at h
    rw [hhv i hi]
    unfold refZ refEta
    rw [(hHa i hi).1, (hHa i hi).2]
    exact h
  have hWB : ∀ j, 0<j → j<F → sq (wf parent left right (refZ fac) j)≠0 ∧
      n1 (TheoremT.cinv (wf parent left right (refZ fac) j)) ≤ WiO P o := by
    intro j hj0 hj
    have hpj := hp j hj0
    have hrec := hinge_recurrence F parent left right Lay (refZ fac) htL hzL j hj0 hj
    rw [hhv j hj, hhv (parent j) (by omega)] at hrec
    exact wf_cinv_le _ _ _ P (SminC o) hrec (hu j hj) (hu (parent j) (by omega)) hS0 (hS j hj)
  have hw : ∀ i, 0<i → i<F → sq (wf parent left right (refZ fac) i)≠0 := fun i h0 h => (hWB i h0 h).1
  have hWi : ∀ j, 0<j → j<F → n1 (TheoremT.cinv (wf parent left right (refZ fac) j)) ≤ WiO P o :=
    fun j h0 h => (hWB j h0 h).2
  have hZc : ∀ i, i<F → ∀ k, n1 (cornerZ (refZ fac i) k) ≤ ZcO P o := fun i hi k =>
    n1_cornerZ_zOf_le _ _ P (SminC o) (hu i hi) (hv i hi) hS0 (hS i hi) k
  have hη : ∀ i, i<F → n1 (refEta fac i) ≤ HηO P o := fun i hi =>
    n1_etaOf_le _ _ _ _ P (SminC o) (DminC o) (hu i hi) (hv i hi) (ha i hi) (hb i hi) hS0 (hS i hi) hD0 (hDm i hi)
  have hHh : ∀ i, i<F → n1 (hingeVec Lay i) ≤ P := fun i hi => by rw [hhv i hi]; exact hu i hi
  have hWi0 : 0 ≤ WiO P o := by
    unfold WiO WiC; exact div_nonneg2 _ _ (by have := Rat.mul_nonneg hP0 hP0; grind) hS0
  have hZc0 : 0 ≤ ZcO P o := Rat.le_trans (n1_nonneg _) (hZc 0 hF 0)
  have hη0 : 0 ≤ HηO P o := Rat.le_trans (n1_nonneg _) (hη 0 hF)
  have hRr0 : 0 ≤ Rr := Rat.le_trans (n1_nonneg _) (hRad 0 hF).1
  generalize hs2 : s2C P (SminC o) (DminC o) o.certificate.error=s2 at *
  have hs20 : 0 ≤ s2 := by
    rw [← hs2]; unfold s2C; exact Rat.mul_nonneg hg3 (by have := power_nonneg o.certificate.error; grind)
  have hs2le : s2 ≤ 5*g3O P o*power o.certificate.error := by rw [← hs2]; exact s2C_le _ _ _ _ hg3
  generalize hWd : WiO P o=Wi at *
  generalize hZd : ZcO P o=Zc at *
  generalize hHd : HηO P o=Hη at *
  -- bounds on ζ and the field
  have hZ := zetaF_bound F parent left right (refZ fac) (refEta fac) Wi Hη hp hWi0 hη0 hWi hη
  have hσ' : ∀ i, i<F → n1 (bodSigma t fac i) ≤ (s2*t)*t := fun i hi => by
    have := hσ i hi; grind
  have hρ0 : 0 ≤ s2*t := Rat.mul_nonneg hs20 (Rat.le_of_lt ht0)
  have hB := zetaF_bound F parent left right (refZ fac) (bodSigma t fac) Wi ((s2*t)*t) hp hWi0
    (Rat.mul_nonneg hρ0 (Rat.le_of_lt ht0)) hWi hσ'
  have hVb := tfield_bound F parent left right Lay (refZ fac) (refEta fac) hp (Wi*Hη) P Zc Hη D hZ hD hHh hZc hη
  have hVb0 : 0 ≤ VbC Wi P Zc Hη D := Rat.le_trans (n1_nonneg _) (hVb 0 hF 0)
  have hVbO : VbO P D o=VbC Wi P Zc Hη D := by rw [← hWd, ← hZd, ← hHd]; rfl
  have hK1' : K1C (Wi*Hη) Wi P Zc Hη Bw (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) D ≤
      power M1 := by
    have e : K1O P Bw Rr D o=K1C (Wi*Hη) Wi P Zc Hη Bw (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) (2*Bw*Rr)
        (2*Bw*VbC Wi P Zc Hη D) D := by rw [← hVbO, ← hWd, ← hZd, ← hHd]; rfl
    rw [← e]; exact hK1
  have hK2' : 10*g3O P o*(K2C Wi P Zc Bw (2*Bw*Rr) (2*Bw*Rr) D+1) ≤ power M2 := by
    have e : K2O P Bw Rr D o=K2C Wi P Zc Bw (2*Bw*Rr) (2*Bw*Rr) D := by rw [← hWd, ← hZd]; rfl
    rw [← e]; exact hK2
  -- nonnegativity of the coefficients
  have hd0 : (0:Rat) ≤ (D : Rat) := Rat.natCast_nonneg
  have hZ0 : 0 ≤ Wi*Hη := Rat.mul_nonneg hWi0 hη0
  have hqB : 0 ≤ qB (Wi*Hη) Wi D := Rat.mul_nonneg hd0 (by grind)
  have heT : 0 ≤ eTC (Wi*Hη) Wi P Zc Hη D := by
    unfold eTC
    have q2 := Rat.mul_nonneg hqB hqB
    have a1 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 2*Zc by grind) hP0) q2
    have a2 := Rat.mul_nonneg hP0 (Rat.mul_nonneg hd0 hZ0)
    have a3 := Rat.mul_nonneg (show 0 ≤ 2*P by grind) (show 0 ≤ qB (Wi*Hη) Wi D*qB (Wi*Hη) Wi D+(D : Rat)*Wi by
      have := Rat.mul_nonneg hd0 hWi0; grind)
    have a4 := Rat.mul_nonneg (show 0 ≤ Hη+1 by grind) (show 0 ≤ P*((D : Rat)*(Wi*Hη))+2*P*(qB (Wi*Hη) Wi D*qB (Wi*Hη) Wi D+(D : Rat)*Wi) by grind)
    exact Rat.mul_nonneg (by grind) (by grind)
  have heR : 0 ≤ eRC Wi P Zc D := by
    unfold eRC
    have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 2*Zc by grind) hP0) (Rat.mul_nonneg hd0 hWi0)
    exact Rat.mul_nonneg (by grind) (by grind)
  have hA0 : 0 ≤ 2*Bw*Rr := by have := Rat.mul_nonneg hBw hRr0; grind
  have hA1 : 0 ≤ 2*Bw*VbC Wi P Zc Hη D := by have := Rat.mul_nonneg hBw hVb0; grind
  -- first row: t·(2 K1) ≤ Γ
  have hK1lo : (D : Rat)*(Wi*(Hη+1)) ≤
      K1C (Wi*Hη) Wi P Zc Hη Bw (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) D := by
    unfold K1C
    have b1 := Rat.mul_nonneg hA1 hA1
    have b2 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 2*Bw by grind) (show 0 ≤ eTC (Wi*Hη) Wi P Zc Hη D+eRC Wi P Zc D by grind))
      (show 0 ≤ 2*Bw*VbC Wi P Zc Hη D+2*Bw*VbC Wi P Zc Hη D by grind)
    have b3 := Rat.mul_nonneg (show 0 ≤ 4*Bw*Bw by have := Rat.mul_nonneg hBw hBw; grind)
      (Rat.mul_nonneg (show 0 ≤ eTC (Wi*Hη) Wi P Zc Hη D+eRC Wi P Zc D by grind)
        (show 0 ≤ eTC (Wi*Hη) Wi P Zc Hη D+eRC Wi P Zc D by grind))
    have b4 := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 2*Bw by grind) (show 0 ≤ 2*Bw*Rr+2*Bw*Rr by grind)) heT
    grind
  have hK1v : 0 ≤ K1C (Wi*Hη) Wi P Zc Hη Bw (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) D := by
    have := Rat.mul_nonneg hd0 (Rat.mul_nonneg hWi0 (show 0 ≤ Hη+1 by grind)); grind
  generalize hK1d : K1C (Wi*Hη) Wi P Zc Hη Bw (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) D=K1
    at hK1' hK1lo hK1v
  have hr1 : t*(2*K1) ≤ Γ := by
    rw [htq, ← hΓd]
    apply gamma_row _ (M1+1) _ _ _ _ _ _ (by rw [power_succ]; grind) hN0 hT0
      (natCast_le_power _ _ (Fib.HSchedule.lt_two_pow_bitLength _))
      (natCast_le_power _ _ (Fib.HSchedule.lt_two_pow_bitLength _))
    rw [hkk]; omega
  -- second row: t·(2 s2 (K2+1)) ≤ Γ
  have hK20 : 0 ≤ K2C Wi P Zc Bw (2*Bw*Rr) (2*Bw*Rr) D := by
    unfold K2C
    exact Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 2*Bw by grind) (show 0 ≤ 2*Bw*Rr+2*Bw*Rr by grind)) heR
  generalize hK2d : K2C Wi P Zc Bw (2*Bw*Rr) (2*Bw*Rr) D=K2 at hK2' hK20
  have hr2 : t*(2*s2*(K2+1)) ≤ Γ := by
    rw [htq, ← hΓd]
    have hpa := power_nonneg o.certificate.error
    have hKK : 2*s2*(K2+1) ≤ power (o.certificate.error+M2) := by
      rw [power_add]
      have m1 := Rat.mul_le_mul_of_nonneg_right hs2le (show 0 ≤ 2*(K2+1) by grind)
      have m2 := Rat.mul_le_mul_of_nonneg_left hK2' hpa
      grind
    apply gamma_row _ (o.certificate.error+M2) _ _ _ _ _ _ hKK hN0 hT0
      (natCast_le_power _ _ (Fib.HSchedule.lt_two_pow_bitLength _))
      (natCast_le_power _ _ (Fib.HSchedule.lt_two_pow_bitLength _))
    have := hrows.2.2.2.1
    rw [hkk]
    have eA : (schedP H x o).A=o.certificate.error := rfl
    omega
  have hρ1 : s2*t ≤ 1 := by
    have : t*(2*s2*(K2+1))=2*(s2*t)+2*(s2*t*K2) := by grind
    have := Rat.mul_nonneg hρ0 hK20
    grind
  -- the corner error and the remainder
  have hE := cornerE_split t (s2*t) (Wi*Hη) Wi P Zc Hη D (Rat.le_of_lt ht0) ht1 hρ0 hρ1 hZ0 hWi0 hP0 hZc0 hη0
  have hE0 : 0 ≤ cornerE t (Wi*Hη) (Wi*((s2*t)*t)) P Zc Hη ((s2*t)*t) D := by
    unfold cornerE
    have hD' : (0 : Rat) ≤ D := Rat.natCast_nonneg
    have st := Rat.mul_nonneg hρ0 (Rat.le_of_lt ht0)
    have w1 := Rat.mul_nonneg hWi0 st
    have q0 := square_nonnegative ((D : Rat)*(t*(Wi*Hη)+Wi*((s2*t)*t)))
    have q1 := Rat.mul_nonneg hD' w1
    have i0 : 0 ≤ ((D : Rat)*(t*(Wi*Hη)+Wi*((s2*t)*t)))*((D : Rat)*(t*(Wi*Hη)+Wi*((s2*t)*t)))+(D : Rat)*(Wi*((s2*t)*t)) := by grind
    have a1 := Rat.mul_nonneg hZc0 (show (0:Rat) ≤ 2*(P*(((D : Rat)*(t*(Wi*Hη)+Wi*((s2*t)*t)))*((D : Rat)*(t*(Wi*Hη)+Wi*((s2*t)*t)))+(D : Rat)*(Wi*((s2*t)*t)))) by
      have := Rat.mul_nonneg hP0 i0; grind)
    have tη := Rat.mul_nonneg (Rat.le_of_lt ht0) hη0
    have a2 := Rat.mul_nonneg (show (0:Rat) ≤ t*Hη+(s2*t)*t by grind)
      (show (0:Rat) ≤ t*(P*((D : Rat)*(Wi*Hη)))+2*(P*(((D : Rat)*(t*(Wi*Hη)+Wi*((s2*t)*t)))*((D : Rat)*(t*(Wi*Hη)+Wi*((s2*t)*t)))+(D : Rat)*(Wi*((s2*t)*t)))) by
        have := Rat.mul_nonneg (Rat.le_of_lt ht0) (Rat.mul_nonneg hP0 (Rat.mul_nonneg hD' hZ0))
        have := Rat.mul_nonneg hP0 i0; grind)
    have a3 := Rat.mul_nonneg st hP0
    exact Rat.mul_nonneg (by grind) (by grind)
  have hrem := remT_split t (s2*t) _ _ _ Bw (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D)
    (Rat.le_of_lt ht0) ht1 hρ0 hρ1 heT heR hBw hA0 hA1 hA0 hA1 hE0 hE
  have hrem' : remT t (cornerE t (Wi*Hη) (Wi*((s2*t)*t)) P Zc Hη ((s2*t)*t) D) Bw (2*Bw*Rr)
      (2*Bw*VbC Wi P Zc Hη D) (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) ≤ Γ*t := by
    have k1 : (2*Bw*VbC Wi P Zc Hη D)*(2*Bw*VbC Wi P Zc Hη D)+
        2*Bw*(eTC (Wi*Hη) Wi P Zc Hη D+eRC Wi P Zc D)*((2*Bw*VbC Wi P Zc Hη D)+(2*Bw*VbC Wi P Zc Hη D))+
        4*Bw*Bw*((eTC (Wi*Hη) Wi P Zc Hη D+eRC Wi P Zc D)*(eTC (Wi*Hη) Wi P Zc Hη D+eRC Wi P Zc D))+
        2*Bw*((2*Bw*Rr)+(2*Bw*Rr))*eTC (Wi*Hη) Wi P Zc Hη D ≤ K1 := by
      rw [← hK1d]; unfold K1C
      have := Rat.mul_nonneg hd0 (Rat.mul_nonneg hWi0 (show 0 ≤ Hη+1 by grind)); grind
    have k2 : 2*Bw*((2*Bw*Rr)+(2*Bw*Rr))*eRC Wi P Zc D=K2 := by rw [← hK2d]; rfl
    rw [k2] at hrem
    have m1 := Rat.mul_le_mul_of_nonneg_left k1 (Rat.le_of_lt ht0)
    have m2 : s2*t*K2 ≤ Γ/2 := by
      have : t*(2*s2*(K2+1))=2*(s2*t*K2)+2*(s2*t) := by grind
      have : (Γ/2)*2=Γ := by rw [Rat.div_def]; grind
      grind
    have m3 : t*K1 ≤ Γ/2 := by
      have : (Γ/2)*2=Γ := by rw [Rat.div_def]; grind
      grind
    have m4 := Rat.mul_le_mul_of_nonneg_left (show t*(2*Bw*VbC Wi P Zc Hη D*(2*Bw*VbC Wi P Zc Hη D)+
        2*Bw*(eTC (Wi*Hη) Wi P Zc Hη D+eRC Wi P Zc D)*(2*Bw*VbC Wi P Zc Hη D+2*Bw*VbC Wi P Zc Hη D)+
        4*Bw*Bw*((eTC (Wi*Hη) Wi P Zc Hη D+eRC Wi P Zc D)*(eTC (Wi*Hη) Wi P Zc Hη D+eRC Wi P Zc D))+
        2*Bw*(2*Bw*Rr+2*Bw*Rr)*eTC (Wi*Hη) Wi P Zc Hη D)+s2*t*K2 ≤ Γ by grind) (Rat.le_of_lt ht0)
    grind
  -- smallness for the corner expansion
  have hsmall : (D : Rat)*(t*(Wi*Hη)+Wi*((s2*t)*t)) ≤ 1 := by
    have e : (D : Rat)*(t*(Wi*Hη)+Wi*((s2*t)*t))=t*((D : Rat)*(Wi*(Hη+s2*t))) := by grind
    rw [e]
    have m1 : (D : Rat)*(Wi*(Hη+s2*t)) ≤ (D : Rat)*(Wi*(Hη+1)) :=
      Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left (by grind) hWi0) hd0
    have m2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans m1 hK1lo) (Rat.le_of_lt ht0)
    grind
  -- Corollary T
  have hC := corTF_of_expansion F parent left right Lay Bod (refZ fac) (bodZ t fac) (refEta fac) (bodSigma t fac) c0
    hp htL htB hzL hzB hnd hc0 hc0pos hh0 Hgt hHg hR U hU t (Wi*Hη) (Wi*((s2*t)*t)) P Zc Hη ((s2*t)*t) D ht0
    hz' hw hZ hB hD hsmall hHh hZc hη hσ' Bw Rr (VbC Wi P Zc Hη D) hRr0 hVb0 hRad hVb Γ hrem'
  apply corTF_mono_C _ _ _ _ _ _ _ _ hC
  have hXC : XCO P Bw Rr D o=(2*Bw*VbC Wi P Zc Hη D)*(2*Bw*Rr)+(2*Bw*Rr)*(2*Bw*VbC Wi P Zc Hη D) := by
    rw [← hVbO]; unfold XCO XC VbO; rw [hWd, hZd, hHd]
  rw [hXC]
  grind

/-- FHT's threshold `2^(25+2LF)·t` under `XCO + Γ ≤ 2^(25+2LF)`. -/
theorem corT_con_body2_fht (H : Interface.W → Nat) (x : Interface.W) (o : SectionD.BinarySourceAssembly.Output)
    (F : Nat) (Bod Lay : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (P Bw Rr : Rat) (D : Nat)
    (h : CorTF F Bod Lay U (AdmW Bw)
      (tSched H x*(XCO P Bw Rr D o+GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T))
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T))
    (hX : XCO P Bw Rr D o+GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T ≤
      power (25+2*bitLength (1799+2*(schedP H x o).N))) :
    CorTF F Bod Lay U (AdmW Bw) (power (25+2*bitLength (1799+2*(schedP H x o).N))*tSched H x)
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T) := by
  apply corTF_mono_C _ _ _ _ _ _ _ _ h
  have ht0 : 0 ≤ tSched H x := by
    have htq : tSched H x=1/power (2*(Con.schedule H x).k) := PropW.squeeze_sq _
    rw [htq]; simp only [Rat.div_def, Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (power_pos _))
  have := Rat.mul_le_mul_of_nonneg_left hX ht0
  grind

end ConvexUnfolding.SectionI.TheoremT
