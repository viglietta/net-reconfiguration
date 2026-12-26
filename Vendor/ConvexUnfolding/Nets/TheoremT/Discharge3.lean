module

public import ConvexUnfolding.Nets.TheoremT.Discharge
public import ConvexUnfolding.Nets.TheoremT.SharpBits

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Corollary T for CON's body with a sharp hinge-length bound: `corT_con_body_gen`, `corT_con_body3`

Module `ConvexUnfolding.Nets.TheoremT.Discharge3`, namespace `ConvexUnfolding.SectionI.TheoremT`.

**What is proved.**
* `corT_con_body_gen`: `ConvexUnfolding.Nets.TheoremT.Discharge.corT_con_body2` (unchanged, kept) with the hinge-length lower bound
  `Smin` made a parameter: hypotheses `hS0 : 0 < Smin`, `hS : Smin ≤ |u_i|²` for every face of the tree, and
  `hS8 : 2^-(8 Cp) ≤ Smin` (only to reuse W3's smallness condition from the schedule). The constants are the
  generic `K1G, K2G, XCG` (in `P, Bw, Rr, D, Smin, Dmin`); `corT_con_body2` is the instance
  `Smin = 2^-(8 Cp)` (`K1O = K1G … (SminC o) (DminC o)` by `rfl`).
* **`corT_con_body3`**: the instance `Smin := SminC4 o = 2^-(4 Cp)`, discharged by `ConvexUnfolding.Nets.TheoremT.SharpBits.facet_rbits4`
  from the footprint orientation `hpos` (already a hypothesis). Hypotheses otherwise those of `corT_con_body2`,
  with `hK1 : K1O4 … ≤ 2^M1` and `hK2 : 10·g3O4·(K2O4+1) ≤ 2^M2` for the sharper constants.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC ConvexUnfolding.SectionI.PropW

/-! ## Generic constants -/

/-- Field bound `Vb` from `P, Smin, Dmin`. -/
def VbG (P : Rat) (D : Nat) (Smin Dmin : Rat) : Rat := VbC (WiC P Smin) P (ZcC P Smin) (HetaC P Smin Dmin) D
/-- `t`-coefficient of the Theorem T remainder, generic. -/
def K1G (P Bw Rr : Rat) (D : Nat) (Smin Dmin : Rat) : Rat :=
  K1C (WiC P Smin*HetaC P Smin Dmin) (WiC P Smin) P (ZcC P Smin) (HetaC P Smin Dmin) Bw (2*Bw*Rr)
    (2*Bw*VbC (WiC P Smin) P (ZcC P Smin) (HetaC P Smin Dmin) D) (2*Bw*Rr)
    (2*Bw*VbC (WiC P Smin) P (ZcC P Smin) (HetaC P Smin Dmin) D) D
/-- `ρ`-coefficient, generic. -/
def K2G (P Bw Rr : Rat) (D : Nat) (Smin : Rat) : Rat := K2C (WiC P Smin) P (ZcC P Smin) Bw (2*Bw*Rr) (2*Bw*Rr) D
/-- First-order part of the Corollary T (i) threshold, generic. -/
def XCG (P Bw Rr : Rat) (D : Nat) (Smin Dmin : Rat) : Rat :=
  XC (WiC P Smin) P (ZcC P Smin) (HetaC P Smin Dmin) Bw Rr D

theorem K1O_eq (P Bw Rr : Rat) (D : Nat) (o : SectionD.BinarySourceAssembly.Output) :
    K1O P Bw Rr D o=K1G P Bw Rr D (SminC o) (DminC o) := rfl
theorem K2O_eq (P Bw Rr : Rat) (D : Nat) (o : SectionD.BinarySourceAssembly.Output) :
    K2O P Bw Rr D o=K2G P Bw Rr D (SminC o) := rfl
theorem XCO_eq (P Bw Rr : Rat) (D : Nat) (o : SectionD.BinarySourceAssembly.Output) :
    XCO P Bw Rr D o=XCG P Bw Rr D (SminC o) (DminC o) := rfl

/-- The sharp hinge-length bound `Smin := 2^-(4 Cp)`. -/
def SminC4 (o : SectionD.BinarySourceAssembly.Output) : Rat := 1/power (4*Con.Cp o)
def K1O4 (P Bw Rr : Rat) (D : Nat) (o : SectionD.BinarySourceAssembly.Output) : Rat := K1G P Bw Rr D (SminC4 o) (DminC o)
def K2O4 (P Bw Rr : Rat) (D : Nat) (o : SectionD.BinarySourceAssembly.Output) : Rat := K2G P Bw Rr D (SminC4 o)
def g3O4 (P : Rat) (o : SectionD.BinarySourceAssembly.Output) : Rat := PropW.g3Const P (SminC4 o) (DminC o)
def XCO4 (P Bw Rr : Rat) (D : Nat) (o : SectionD.BinarySourceAssembly.Output) : Rat := XCG P Bw Rr D (SminC4 o) (DminC o)

theorem SminC4_pos (o : SectionD.BinarySourceAssembly.Output) : 0<SminC4 o := by
  unfold SminC4; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (power_pos _)

theorem SminC4_ge (o : SectionD.BinarySourceAssembly.Output) : 1/power (8*Con.Cp o) ≤ SminC4 o :=
  one_div_anti _ _ (power_pos _) (power_mono (4*Con.Cp o) (8*Con.Cp o) (by omega))

/-! ## The generic theorem -/

/-- **Corollary T (FIB's `CorT` form) for CON's body, every `H`, generic hinge-length bound `Smin`.** -/
theorem corT_con_body_gen (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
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
    -- the hinge-length lower bound used for `Smin`
    (Smin : Rat) (hS0 : 0<Smin) (hS : ∀ i, i<F → Smin ≤ sq (PropW.faceU ((fac i).value 0)))
    (hS8 : 1/power (8*Con.Cp o) ≤ Smin)
    -- box (R-box)
    (P : Rat) (hP : 1 ≤ P) (hP100 : 60*P ≤ power 100)
    (hu : ∀ i, i<F → n1 (PropW.faceU ((fac i).value 0)) ≤ P) (hv : ∀ i, i<F → n1 (PropW.faceV ((fac i).value 0)) ≤ P)
    (ha : ∀ i, i<F → (PropW.faceA ((fac i).value 0)).abs ≤ P) (hb : ∀ i, i<F → (PropW.faceB ((fac i).value 0)).abs ≤ P)
    -- layout radius, depth, weights
    (Rr Bw : Rat) (D : Nat) (hBw : 0 ≤ Bw)
    (hD : ∀ i, i<F → (anc parent i i).length ≤ D)
    (hRad : ∀ i, i<F → n1 (Lay i).a ≤ Rr ∧ n1 (Lay i).b ≤ Rr ∧ n1 (Lay i).c ≤ Rr)
    -- t-free numerical conditions
    (M1 M2 : Nat) (hK1 : K1G P Bw Rr D Smin (DminC o) ≤ power M1)
    (hrow1 : M1+1+gammaExponent (schedP H x o)+bitLength (schedP H x o).N+2*bitLength (schedP H x o).T ≤
      2*squeezePower (schedP H x o))
    (hK2 : 10*PropW.g3Const P Smin (DminC o)*(K2G P Bw Rr D Smin+1) ≤ power M2) (hrow2 : M2 ≤ determinantBits (schedP H x o)) :
    CorTF F Bod Lay U (AdmW Bw)
      (tSched H x*(XCG P Bw Rr D Smin (DminC o)+GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T))
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T) := by
  have hP0 : 0 ≤ P := by grind
  -- (R-bits)
  have hD0 : 0<DminC o := by unfold DminC; rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (power_pos _)
  have hDm : ∀ i, i<F → DminC o ≤ det (PropW.faceU ((fac i).value 0)) (PropW.faceV ((fac i).value 0)) :=
    fun i hi => (facet_rbits H x src hx o hr (fac i) (hfac i hi) (hpos i hi)).1
  have hg3 : 0 ≤ PropW.g3Const P Smin (DminC o) := g3Const_nonneg P _ _ hP0 hS0 hD0
  -- W3's smallness conditions from the schedule
  have hsf := Val.schedule_facts H x o hr
  have hsm := small_sched o.certificate.error (Con.schedule H x).k (Con.Cp o) P hsf.1
    (Nat.le_trans (Nat.mul_le_mul_left 296 (Con.Cp_le_Cv o)) hsf.2) hP0 hP100 (tSched H x) (PropW.squeeze_sq _)
  -- the G3 remainder (W3)
  have hσ : ∀ i, i<F → n1 (bodSigma (tSched H x) fac i) ≤
      s2C P Smin (DminC o) o.certificate.error*(tSched H x*tSched H x) := by
    intro i hi
    have h3 := PropW.final_face_expansion_tt H x src hx o hr (fac i) (hfac i hi) P Smin (DminC o) hP (hu i hi)
      (hv i hi) (ha i hi) (hb i hi) hS0 (hS i hi) hD0 (hDm i hi) hsm.1 (Rat.le_trans hsm.2 hS8)
    have e : PropW.g3Const P Smin (DminC o)*(4*(power o.certificate.error*tSched H x*tSched H x)+
        tSched H x*tSched H x)=s2C P Smin (DminC o) o.certificate.error*(tSched H x*tSched H x) := by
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
      n1 (TheoremT.cinv (wf parent left right (refZ fac) j)) ≤ WiC P Smin := by
    intro j hj0 hj
    have hpj := hp j hj0
    have hrec := hinge_recurrence F parent left right Lay (refZ fac) htL hzL j hj0 hj
    rw [hhv j hj, hhv (parent j) (by omega)] at hrec
    exact wf_cinv_le _ _ _ P Smin hrec (hu j hj) (hu (parent j) (by omega)) hS0 (hS j hj)
  have hw : ∀ i, 0<i → i<F → sq (wf parent left right (refZ fac) i)≠0 := fun i h0 h => (hWB i h0 h).1
  have hWi : ∀ j, 0<j → j<F → n1 (TheoremT.cinv (wf parent left right (refZ fac) j)) ≤ WiC P Smin :=
    fun j h0 h => (hWB j h0 h).2
  have hZc : ∀ i, i<F → ∀ k, n1 (cornerZ (refZ fac i) k) ≤ ZcC P Smin := fun i hi k =>
    n1_cornerZ_zOf_le _ _ P Smin (hu i hi) (hv i hi) hS0 (hS i hi) k
  have hη : ∀ i, i<F → n1 (refEta fac i) ≤ HetaC P Smin (DminC o) := fun i hi =>
    n1_etaOf_le _ _ _ _ P Smin (DminC o) (hu i hi) (hv i hi) (ha i hi) (hb i hi) hS0 (hS i hi) hD0 (hDm i hi)
  have hHh : ∀ i, i<F → n1 (hingeVec Lay i) ≤ P := fun i hi => by rw [hhv i hi]; exact hu i hi
  have hWi0 : 0 ≤ WiC P Smin := by
    unfold WiC; exact div_nonneg2 _ _ (by have := Rat.mul_nonneg hP0 hP0; grind) hS0
  have hZc0 : 0 ≤ ZcC P Smin := Rat.le_trans (n1_nonneg _) (hZc 0 hF 0)
  have hη0 : 0 ≤ HetaC P Smin (DminC o) := Rat.le_trans (n1_nonneg _) (hη 0 hF)
  have hRr0 : 0 ≤ Rr := Rat.le_trans (n1_nonneg _) (hRad 0 hF).1
  generalize hs2 : s2C P Smin (DminC o) o.certificate.error=s2 at *
  have hs20 : 0 ≤ s2 := by
    rw [← hs2]; unfold s2C; exact Rat.mul_nonneg hg3 (by have := power_nonneg o.certificate.error; grind)
  have hs2le : s2 ≤ 5*PropW.g3Const P Smin (DminC o)*power o.certificate.error := by rw [← hs2]; exact s2C_le _ _ _ _ hg3
  generalize hWd : WiC P Smin=Wi at *
  generalize hZd : ZcC P Smin=Zc at *
  generalize hHd : HetaC P Smin (DminC o)=Hη at *
  -- bounds on ζ and the field
  have hZ := zetaF_bound F parent left right (refZ fac) (refEta fac) Wi Hη hp hWi0 hη0 hWi hη
  have hσ' : ∀ i, i<F → n1 (bodSigma t fac i) ≤ (s2*t)*t := fun i hi => by
    have := hσ i hi; grind
  have hρ0 : 0 ≤ s2*t := Rat.mul_nonneg hs20 (Rat.le_of_lt ht0)
  have hB := zetaF_bound F parent left right (refZ fac) (bodSigma t fac) Wi ((s2*t)*t) hp hWi0
    (Rat.mul_nonneg hρ0 (Rat.le_of_lt ht0)) hWi hσ'
  have hVb := tfield_bound F parent left right Lay (refZ fac) (refEta fac) hp (Wi*Hη) P Zc Hη D hZ hD hHh hZc hη
  have hVb0 : 0 ≤ VbC Wi P Zc Hη D := Rat.le_trans (n1_nonneg _) (hVb 0 hF 0)
  have hK1' : K1C (Wi*Hη) Wi P Zc Hη Bw (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) D ≤
      power M1 := by
    have e : K1G P Bw Rr D Smin (DminC o)=K1C (Wi*Hη) Wi P Zc Hη Bw (2*Bw*Rr) (2*Bw*VbC Wi P Zc Hη D) (2*Bw*Rr)
        (2*Bw*VbC Wi P Zc Hη D) D := by rw [← hWd, ← hZd, ← hHd]; rfl
    rw [← e]; exact hK1
  have hK2' : 10*PropW.g3Const P Smin (DminC o)*(K2C Wi P Zc Bw (2*Bw*Rr) (2*Bw*Rr) D+1) ≤ power M2 := by
    have e : K2G P Bw Rr D Smin=K2C Wi P Zc Bw (2*Bw*Rr) (2*Bw*Rr) D := by rw [← hWd, ← hZd]; rfl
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
  have hXC : XCG P Bw Rr D Smin (DminC o)=(2*Bw*VbC Wi P Zc Hη D)*(2*Bw*Rr)+(2*Bw*Rr)*(2*Bw*VbC Wi P Zc Hη D) := by
    rw [← hWd, ← hZd, ← hHd]; rfl
  rw [hXC]
  grind

/-- **Corollary T for CON's body with `Smin = 2^-(4 Cp)`** (instance of `corT_con_body_gen`). -/
theorem corT_con_body3 (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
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
    (P : Rat) (hP : 1 ≤ P) (hP100 : 60*P ≤ power 100)
    (hu : ∀ i, i<F → n1 (PropW.faceU ((fac i).value 0)) ≤ P) (hv : ∀ i, i<F → n1 (PropW.faceV ((fac i).value 0)) ≤ P)
    (ha : ∀ i, i<F → (PropW.faceA ((fac i).value 0)).abs ≤ P) (hb : ∀ i, i<F → (PropW.faceB ((fac i).value 0)).abs ≤ P)
    (Rr Bw : Rat) (D : Nat) (hBw : 0 ≤ Bw)
    (hD : ∀ i, i<F → (anc parent i i).length ≤ D)
    (hRad : ∀ i, i<F → n1 (Lay i).a ≤ Rr ∧ n1 (Lay i).b ≤ Rr ∧ n1 (Lay i).c ≤ Rr)
    (M1 M2 : Nat) (hK1 : K1O4 P Bw Rr D o ≤ power M1)
    (hrow1 : M1+1+gammaExponent (schedP H x o)+bitLength (schedP H x o).N+2*bitLength (schedP H x o).T ≤
      2*squeezePower (schedP H x o))
    (hK2 : 10*g3O4 P o*(K2O4 P Bw Rr D o+1) ≤ power M2) (hrow2 : M2 ≤ determinantBits (schedP H x o)) :
    CorTF F Bod Lay U (AdmW Bw)
      (tSched H x*(XCO4 P Bw Rr D o+GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T))
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T) :=
  corT_con_body_gen H x src hx o hr F parent left right Lay Bod c0 Hgt U fac hF hp htL htB hnd hc0 hc0pos hh0 hHg hU
    hfac hzL hzB hhv hHa hpos (SminC4 o) (SminC4_pos o)
    (fun i hi => facet_rbits4 H x src hx o hr (fac i) (hfac i hi) (hpos i hi)) (SminC4_ge o)
    P hP hP100 hu hv ha hb Rr Bw D hBw hD hRad M1 M2 hK1 hrow1 hK2 hrow2

end ConvexUnfolding.SectionI.TheoremT
