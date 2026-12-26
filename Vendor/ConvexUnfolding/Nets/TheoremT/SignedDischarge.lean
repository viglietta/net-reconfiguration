module

public import ConvexUnfolding.Nets.TheoremT.PermutedExpansion

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Corollary T with signed, reordered facet ratios
This additive extension of Discharge3 retains its numerical proof, replaces the
positive stored determinant by the derived absolute determinant gap, and uses
squared hinge lengths. The explicit hinge bound accommodates rotated layouts.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionI

theorem corT_con_body7_gen (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3) (Lay Bod : Nat → Triangle Rat) (c0 : Point Rat)
    (Hgt : Nat → Fin 3 → Rat) (U : Nat → Fin 3 → Point Rat) (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order) (flip : Nat → Bool)
    (hF : 0<F) (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (htB : TreeGlued F parent left right Bod)
    (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hc0 : cmul c0 (hingeVec Bod 0)=hingeVec Lay 0) (hc0pos : 0<sq c0) (hh0 : 0<n1 (hingeVec Lay 0))
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i))
    (hU : FirstOrderField F parent left right Lay Hgt U)
    -- identification of the tree's faces with CON's facets (labels and orientation)
    (hfac : ∀ i, i<F → fac i ∈ o.facets)
    (hzL : ∀ i, i<F → HasRatio (Lay i) (refZ7 fac ord flip i))
    (hzB : ∀ i, i<F → HasRatio (Bod i) (bodZ7 (tSched H x) fac ord flip i))
    (hsq : ∀ i, i<F → sq (hingeVec Lay i)=sq (PropW.faceU (permValue (ord i) ((fac i).value 0))))
    (hHa : ∀ i, i<F → PropW.faceA (permValue (ord i) ((fac i).value 0))=Hgt i 1-Hgt i 0 ∧ PropW.faceB (permValue (ord i) ((fac i).value 0))=Hgt i 2-Hgt i 0)
    -- the hinge-length lower bound used for `Smin`
    (Smin : Rat) (hS0 : 0<Smin) (hS : ∀ i, i<F → Smin ≤ sq (PropW.faceU (permValue (ord i) ((fac i).value 0))))
    (hS8 : 1/power (8*Con.Cp o) ≤ Smin)
    -- box (R-box)
    (P : Rat) (hP : 1 ≤ P) (hP100 : 60*P ≤ power 100)
    (hu : ∀ i, i<F → n1 (PropW.faceU (permValue (ord i) ((fac i).value 0))) ≤ P) (hv : ∀ i, i<F → n1 (PropW.faceV (permValue (ord i) ((fac i).value 0))) ≤ P)
    (ha : ∀ i, i<F → (PropW.faceA (permValue (ord i) ((fac i).value 0))).abs ≤ P) (hb : ∀ i, i<F → (PropW.faceB (permValue (ord i) ((fac i).value 0))).abs ≤ P)
    (hHh : ∀ i, i<F → n1 (hingeVec Lay i) ≤ P)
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
  have hDm : ∀ i, i<F → DminC o ≤ (det (PropW.faceU (permValue (ord i) ((fac i).value 0)))
      (PropW.faceV (permValue (ord i) ((fac i).value 0)))).abs :=
    fun i hi => (perm_facet_bits H x src hx o hr (fac i) (hfac i hi) (ord i)).1
  have hg3 : 0 ≤ PropW.g3Const P Smin (DminC o) := g3Const_nonneg P _ _ hP0 hS0 hD0
  -- W3's smallness conditions from the schedule
  have hsf := Val.schedule_facts H x o hr
  have hsm := small_sched o.certificate.error (Con.schedule H x).k (Con.Cp o) P hsf.1
    (Nat.le_trans (Nat.mul_le_mul_left 296 (Con.Cp_le_Cv o)) hsf.2) hP0 hP100 (tSched H x) (PropW.squeeze_sq _)
  -- the G3 remainder (W3)
  have hσ : ∀ i, i<F → n1 (bodSigma7 (tSched H x) fac ord flip i) ≤
      s2C P Smin (DminC o) o.certificate.error*(tSched H x*tSched H x) := by
    intro i hi
    have h3 := signed_final_expansion H x src hx o hr fac ord flip i (hfac i hi) P Smin (DminC o) hP (hu i hi)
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
  have hz' : ∀ i, i<F → bodZ7 (tSched H x) fac ord flip i=
      add (add (refZ7 fac ord flip i) (PropW.smul (tSched H x) (refEta7 fac ord flip i))) (bodSigma7 (tSched H x) fac ord flip i) :=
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
  have hR : ∀ i, i<F → RatioEqs (refZ7 fac ord flip i) (refEta7 fac ord flip i)
      (hingeVec Lay i) (Hgt i 0) (Hgt i 1) (Hgt i 2) := by
    intro i hi
    have hs : sq (faceU (permValue (ord i) ((fac i).value 0)))≠0 := by have := hS i hi; grind
    have hd := perm_det_ne H x src hx o hr (fac i) (hfac i hi) (ord i)
    have hr := absRatioEqs (faceU (permValue (ord i) ((fac i).value 0)))
      (faceV (permValue (ord i) ((fac i).value 0))) (hingeVec Lay i) (Hgt i 0)
      (faceA (permValue (ord i) ((fac i).value 0))) (faceB (permValue (ord i) ((fac i).value 0)))
      hs hd (hsq i hi)
    have h := ratioEqs_signMap (flip i) _ _ (hingeVec Lay i) (hingeVec Lay i) _ _ _ rfl hr
    have e1 : Hgt i 0+faceA (permValue (ord i) ((fac i).value 0))=Hgt i 1 := by have := (hHa i hi).1; grind
    have e2 : Hgt i 0+faceB (permValue (ord i) ((fac i).value 0))=Hgt i 2 := by have := (hHa i hi).2; grind
    rw [e1, e2] at h
    exact h
  have hWB : ∀ j, 0<j → j<F → sq (wf parent left right (refZ7 fac ord flip) j)≠0 ∧
      n1 (ConvexUnfolding.SectionI.TheoremT.cinv (wf parent left right (refZ7 fac ord flip) j)) ≤ WiC P Smin := by
    intro j hj0 hj
    have hpj := hp j hj0
    have hrec := hinge_recurrence F parent left right Lay (refZ7 fac ord flip) htL hzL j hj0 hj
    exact wf_cinv_le _ _ _ P Smin hrec (hHh j hj) (hHh (parent j) (by omega)) hS0
      (by rw [hsq j hj]; exact hS j hj)
  have hw : ∀ i, 0<i → i<F → sq (wf parent left right (refZ7 fac ord flip) i)≠0 := fun i h0 h => (hWB i h0 h).1
  have hWi : ∀ j, 0<j → j<F → n1 (ConvexUnfolding.SectionI.TheoremT.cinv
      (wf parent left right (refZ7 fac ord flip) j)) ≤ WiC P Smin := fun j h0 h => (hWB j h0 h).2
  have hZc : ∀ i, i<F → ∀ k, n1 (cornerZ (refZ7 fac ord flip i) k) ≤ ZcC P Smin := fun i hi k =>
    signed_corner_bound (flip i) _ _ P Smin (hu i hi) (hv i hi) hS0 (hS i hi) k
  have hη : ∀ i, i<F → n1 (refEta7 fac ord flip i) ≤ HetaC P Smin (DminC o) := by
    intro i hi
    unfold refEta7
    rw [signMap_n1]
    exact absEta_bound _ _ _ _ P Smin (DminC o) (hu i hi) (hv i hi) (ha i hi) (hb i hi)
      hS0 (hS i hi) hD0 (hDm i hi)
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
  have hZ := zetaF_bound F parent left right (refZ7 fac ord flip) (refEta7 fac ord flip) Wi Hη hp hWi0 hη0 hWi hη
  have hσ' : ∀ i, i<F → n1 (bodSigma7 t fac ord flip i) ≤ (s2*t)*t := fun i hi => by
    have := hσ i hi; grind
  have hρ0 : 0 ≤ s2*t := Rat.mul_nonneg hs20 (Rat.le_of_lt ht0)
  have hB := zetaF_bound F parent left right (refZ7 fac ord flip) (bodSigma7 t fac ord flip) Wi ((s2*t)*t) hp hWi0
    (Rat.mul_nonneg hρ0 (Rat.le_of_lt ht0)) hWi hσ'
  have hVb := tfield_bound F parent left right Lay (refZ7 fac ord flip) (refEta7 fac ord flip) hp (Wi*Hη) P Zc Hη D hZ hD hHh hZc hη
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
  have hC := corTF_of_expansion F parent left right Lay Bod (refZ7 fac ord flip) (bodZ7 t fac ord flip) (refEta7 fac ord flip) (bodSigma7 t fac ord flip) c0
    hp htL htB hzL hzB hnd hc0 hc0pos hh0 Hgt hHg hR U hU t (Wi*Hη) (Wi*((s2*t)*t)) P Zc Hη ((s2*t)*t) D ht0
    hz' hw hZ hB hD hsmall hHh hZc hη hσ' Bw Rr (VbC Wi P Zc Hη D) hRr0 hVb0 hRad hVb Γ hrem'
  apply corTF_mono_C _ _ _ _ _ _ _ _ hC
  have hXC : XCG P Bw Rr D Smin (DminC o)=(2*Bw*VbC Wi P Zc Hη D)*(2*Bw*Rr)+(2*Bw*Rr)*(2*Bw*VbC Wi P Zc Hη D) := by
    rw [← hWd, ← hZd, ← hHd]; rfl
  rw [hXC]
  grind


#print axioms corT_con_body7_gen
end ConvexUnfolding.SectionJ.TheoremT
