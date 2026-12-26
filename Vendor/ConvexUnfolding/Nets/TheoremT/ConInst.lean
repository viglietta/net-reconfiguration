module

public import ConvexUnfolding.Nets.TheoremT.ConBody
public import ConvexUnfolding.Nets.PropW.FaceTT
public import ConvexUnfolding.Nets.PropW.Schedule
public import ConvexUnfolding.Nets.Fibers.HSchedule

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T / Corollary T for CON's body at every `H` (FIB's `CorT` form)

Module `ConvexUnfolding.Nets.TheoremT.ConInst`, namespace `ConvexUnfolding.SectionI.TheoremT`.

For a valid word `x`, any height function `H`, `o` with `Con.reference H x = some o`, the scheduled parameter
`t = squeezeOf(k)²` (`k = (Con.schedule H x).k`), and a tree of `F` faces whose face `i` is the facet `fac i` of
`o.facets`:

* the layout ratio of face `i` is the reference footprint ratio `refZ fac i = zOf u v` (u, v the reference
  footprint edges of `fac i`), its first-order ratio is `refEta fac i = etaOf u v a b` (a, b the reference height
  differences), and the body ratio is `bodZ t fac i = finalRatio …` (W3's ratio of the final facet with its record
  area) — these identifications are the hypotheses `hzL`, `hzB`, `hhv`, `hHa` (label/orientation agreement of the
  tree's development with CON's facets: VAL / W's G4);
* W3's `final_face_expansion_tt` supplies the remainder `n1 σ ≤ g3Const·(4·2^A t² + t²)` for every face;
* FIB's `HSchedule.rows` (K-det) and W's `squeeze_sq` supply the schedule.

**`corT_con_body`** concludes `CorTF F Bod Lay U (AdmW Bw) (2^(25+2LF)·t) (GammaFHT γ N T)`, i.e. FIB's
`H2W.CorT` on the faces of the tree, with FHT's `Γ = 2^-γ/(N T²)`, `γ = gammaExponent`, for **every first-order
field `U` of the tree itself**. The remaining hypotheses are reference-level:
per-face constants `P, Smin, Dmin` (W3), layout bounds `Hh, Zc, Wi, Hη, Rr`, depth `D`, the two `t`-free
numerical conditions `remK ≤ 2^M`, `M ≤ A + ell + 1` and `X + remK ≤ 2^(25+2LF)`, and W3's two smallness
conditions.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC ConvexUnfolding.SectionI.PropW

/-- The scheduled parameter `t = s²`. -/
def tSched (H : Interface.W → Nat) (x : Interface.W) : Rat :=
  Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k

/-- Reference footprint ratio of facet `fac i`. -/
def refZ (fac : Nat → LiteralStellarBirth.EFacet) (i : Nat) : Point Rat :=
  zOf (PropW.faceU ((fac i).value 0)) (PropW.faceV ((fac i).value 0))

/-- First-order ratio of facet `fac i` (from the reference heights). -/
def refEta (fac : Nat → LiteralStellarBirth.EFacet) (i : Nat) : Point Rat :=
  etaOf (PropW.faceU ((fac i).value 0)) (PropW.faceV ((fac i).value 0))
    (PropW.faceA ((fac i).value 0)) (PropW.faceB ((fac i).value 0))

/-- The ratio of the final facet (record area), W3's `finalRatio`. -/
def bodZ (t : Rat) (fac : Nat → LiteralStellarBirth.EFacet) (i : Nat) : Point Rat :=
  PropW.finalRatio (PropW.faceU ((fac i).value t)) (PropW.faceV ((fac i).value t))
    (PropW.faceA ((fac i).value t)) (PropW.faceB ((fac i).value t)) t
    (2*SectionC.PointwiseEvaluation.value t (LiteralBodyCertificate.physicalArea (fac i)))

/-- The G3 remainder `σ = z' − z − t η`. -/
def bodSigma (t : Rat) (fac : Nat → LiteralStellarBirth.EFacet) (i : Nat) : Point Rat :=
  sub (sub (bodZ t fac i) (refZ fac i)) (PropW.smul t (refEta fac i))

/-- The schedule inputs of CON's body. -/
def schedP (H : Interface.W → Nat) (x : Interface.W) (o : SectionD.BinarySourceAssembly.Output) : Inputs :=
  withDefaults (Interface.srcN x) (Interface.srcT x) (H x) o.certificate.error o.certificate.domain (Con.Cv o)
    (some (Con.Cp o))

/-- `t²`-coefficient of W3's remainder: `g3Const·(4·2^A + 1)`. -/
def s2C (P Smin Dmin : Rat) (A : Nat) : Rat := PropW.g3Const P Smin Dmin*(4*power A+1)

/-- Bound on the explicit field from the layout constants (`tfield_bound` with `Z = Wi·Hη`). -/
def VbC (Wi Hh Zc Hη : Rat) (D : Nat) : Rat := ((D : Rat)+1)*(Zc*(Hh*((D : Rat)*(Wi*Hη)))+Hη*Hh)

/-- The `t`-free coefficient `remK` for the CON instantiation. -/
def KC (Wi Hh Zc Hη s2 Bw Rr : Rat) (D : Nat) : Rat :=
  remK (cornerE2 (Wi*Hη) (Wi*s2) Hh Zc Hη s2 D) Bw (2*Bw*Rr) (2*Bw*VbC Wi Hh Zc Hη D) (2*Bw*Rr)
    (2*Bw*VbC Wi Hh Zc Hη D)

/-- The first-order part of the second inequality: `A1 B0 + A0 B1`. -/
def XC (Wi Hh Zc Hη Bw Rr : Rat) (D : Nat) : Rat :=
  (2*Bw*VbC Wi Hh Zc Hη D)*(2*Bw*Rr)+(2*Bw*Rr)*(2*Bw*VbC Wi Hh Zc Hη D)

theorem corTF_mono_C (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C C' Γ : Rat) (h : CorTF F X Lay V Adm C Γ) (hC : C ≤ C') :
    CorTF F X Lay V Adm C' Γ :=
  ⟨fun f g wa wb wc hf hg ha hb hc hD => h.1 f g wa wb wc hf hg ha hb hc (by grind), h.2⟩

theorem natCast_le_power (n b : Nat) (h : n<2^b) : (n : Rat) ≤ power b := by
  have := Rat.natCast_le_natCast.mpr (Nat.le_of_lt h)
  rw [Rat.natCast_pow] at this
  exact this

theorem cornerE2_nonneg (Z b2 Hh Zc Hη s2 : Rat) (D : Nat) (hZ : 0 ≤ Z) (hb : 0 ≤ b2) (hH : 0 ≤ Hh)
    (hZc : 0 ≤ Zc) (hη : 0 ≤ Hη) (hs : 0 ≤ s2) : 0 ≤ cornerE2 Z b2 Hh Zc Hη s2 D := by
  have hD : (0 : Rat) ≤ D := Rat.natCast_nonneg
  have q0 : 0 ≤ ((D : Rat)*(Z+b2))*((D : Rat)*(Z+b2))+(D : Rat)*b2 := by
    have := square_nonnegative ((D : Rat)*(Z+b2)); have := Rat.mul_nonneg hD hb; grind
  have a1 := Rat.mul_nonneg hZc (show (0:Rat) ≤ 2*(Hh*(((D : Rat)*(Z+b2))*((D : Rat)*(Z+b2))+(D : Rat)*b2)) by
    have := Rat.mul_nonneg hH q0; grind)
  have a2 := Rat.mul_nonneg (show (0:Rat) ≤ Hη+s2 by grind)
    (show (0:Rat) ≤ Hh*((D : Rat)*Z)+2*(Hh*(((D : Rat)*(Z+b2))*((D : Rat)*(Z+b2))+(D : Rat)*b2)) by
      have := Rat.mul_nonneg hH (Rat.mul_nonneg hD hZ); have := Rat.mul_nonneg hH q0; grind)
  have a3 := Rat.mul_nonneg hs hH
  unfold cornerE2
  exact Rat.mul_nonneg (by grind) (by grind)

theorem remK_nonneg (e2 Bw A0 A1 B0 B1 : Rat) (he : 0 ≤ e2) (hBw : 0 ≤ Bw) (h0 : 0 ≤ A0) (h1 : 0 ≤ A1)
    (h2 : 0 ≤ B0) (h3 : 0 ≤ B1) : 0 ≤ remK e2 Bw A0 A1 B0 B1 := by
  have c : 0 ≤ 2*Bw*e2 := by have := Rat.mul_nonneg hBw he; grind
  have a1 := Rat.mul_nonneg h1 h3
  have a2 := Rat.mul_nonneg (show 0 ≤ A0+A1 by grind) c
  have a3 := Rat.mul_nonneg c (show 0 ≤ B0+B1+2*Bw*e2 by grind)
  unfold remK; grind

/-- **Corollary T (FIB's `CorT` form) for CON's body, every `H`.** -/
theorem corT_con_body (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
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
    -- W3's per-face reference constants
    (P Smin Dmin : Rat) (hP : 1 ≤ P)
    (hu : ∀ i, i<F → n1 (PropW.faceU ((fac i).value 0)) ≤ P) (hv : ∀ i, i<F → n1 (PropW.faceV ((fac i).value 0)) ≤ P)
    (ha : ∀ i, i<F → (PropW.faceA ((fac i).value 0)).abs ≤ P) (hb : ∀ i, i<F → (PropW.faceB ((fac i).value 0)).abs ≤ P)
    (hS0 : 0<Smin) (hS : ∀ i, i<F → Smin ≤ sq (PropW.faceU ((fac i).value 0)))
    (hD0 : 0<Dmin) (hDm : ∀ i, i<F → Dmin ≤ det (PropW.faceU ((fac i).value 0)) (PropW.faceV ((fac i).value 0)))
    (hg3 : 0 ≤ PropW.g3Const P Smin Dmin)
    (he1 : 4*(power o.certificate.error*tSched H x*tSched H x)+tSched H x*tSched H x ≤ 1)
    (hsm3 : 12*P*(4*(power o.certificate.error*tSched H x*tSched H x)+tSched H x*tSched H x) ≤ Smin)
    -- layout constants
    (Wi Hh Zc Hη Rr Bw : Rat) (D : Nat) (hWi0 : 0 ≤ Wi) (hBw : 0 ≤ Bw)
    (hw : ∀ i, 0<i → i<F → sq (wf parent left right (refZ fac) i)≠0)
    (hWi : ∀ j, 0<j → j<F → n1 (TheoremT.cinv (wf parent left right (refZ fac) j)) ≤ Wi)
    (hD : ∀ i, i<F → (anc parent i i).length ≤ D)
    (hHh : ∀ i, i<F → n1 (hingeVec Lay i) ≤ Hh) (hZc : ∀ i, i<F → ∀ k, n1 (cornerZ (refZ fac i) k) ≤ Zc)
    (hη : ∀ i, i<F → n1 (refEta fac i) ≤ Hη)
    (hRad : ∀ i, i<F → n1 (Lay i).a ≤ Rr ∧ n1 (Lay i).b ≤ Rr ∧ n1 (Lay i).c ≤ Rr)
    (hsmall : (D : Rat)*(tSched H x*(Wi*Hη)+Wi*(s2C P Smin Dmin o.certificate.error*(tSched H x*tSched H x))) ≤ 1)
    -- t-free numerical conditions
    (M : Nat) (hK : KC Wi Hh Zc Hη (s2C P Smin Dmin o.certificate.error) Bw Rr D ≤ power M)
    (hMrow : M ≤ (schedP H x o).A+determinantBits (schedP H x o)+1)
    (hX : XC Wi Hh Zc Hη Bw Rr D+KC Wi Hh Zc Hη (s2C P Smin Dmin o.certificate.error) Bw Rr D ≤
      power (25+2*bitLength (1799+2*(schedP H x o).N))) :
    CorTF F Bod Lay U (AdmW Bw) (power (25+2*bitLength (1799+2*(schedP H x o).N))*tSched H x)
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T) := by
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
  generalize hT : tSched H x=t at *
  -- nonnegativity of the constants
  have hHh0 : 0 ≤ Hh := Rat.le_trans (n1_nonneg _) (hHh 0 hF)
  have hZc0 : 0 ≤ Zc := Rat.le_trans (n1_nonneg _) (hZc 0 hF 0)
  have hη0 : 0 ≤ Hη := Rat.le_trans (n1_nonneg _) (hη 0 hF)
  have hRr0 : 0 ≤ Rr := Rat.le_trans (n1_nonneg _) (hRad 0 hF).1
  generalize hs2 : s2C P Smin Dmin o.certificate.error=s2 at *
  have hs20 : 0 ≤ s2 := by
    rw [← hs2]; unfold s2C; exact Rat.mul_nonneg hg3 (by have := power_nonneg o.certificate.error; grind)
  -- the G3 remainder (W3)
  have hσ : ∀ i, i<F → n1 (bodSigma t fac i) ≤ s2*(t*t) := by
    intro i hi
    have h3 := PropW.final_face_expansion_tt H x src hx o hr (fac i) (hfac i hi) P Smin Dmin hP (hu i hi) (hv i hi)
      (ha i hi) (hb i hi) hS0 (hS i hi) hD0 (hDm i hi) (by rw [← hT] at he1; exact he1)
      (by rw [← hT] at hsm3; exact hsm3)
    have e : PropW.g3Const P Smin Dmin*(4*(power o.certificate.error*tSched H x*tSched H x)+tSched H x*tSched H x)=
        s2*(t*t) := by
      rw [hT, ← hs2]; unfold s2C; grind
    rw [← e]
    rw [← hT]
    exact h3
  have hz' : ∀ i, i<F → bodZ t fac i=add (add (refZ fac i) (PropW.smul t (refEta fac i))) (bodSigma t fac i) :=
    fun i _ => sigma_split _ _ _ t
  -- the first-order ratio equations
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
  -- edge-factor bounds
  have hZ := zetaF_bound F parent left right (refZ fac) (refEta fac) Wi Hη hp hWi0 hη0 hWi hη
  have hB := zetaF_bound F parent left right (refZ fac) (bodSigma t fac) Wi (s2*(t*t)) hp hWi0
    (Rat.mul_nonneg hs20 (Rat.mul_nonneg (Rat.le_of_lt ht0) (Rat.le_of_lt ht0))) hWi hσ
  have hVb := tfield_bound F parent left right Lay (refZ fac) (refEta fac) hp (Wi*Hη) Hh Zc Hη D hZ hD hHh hZc hη
  have hVb0 : 0 ≤ VbC Wi Hh Zc Hη D := Rat.le_trans (n1_nonneg _) (hVb 0 hF 0)
  -- the remainder: remT ≤ t² KC
  have hE := cornerE_le t (Wi*Hη) (Wi*(s2*(t*t))) Hh Zc Hη (s2*(t*t)) (Wi*s2) s2 D (Rat.le_of_lt ht0) ht1
    (Rat.mul_nonneg hWi0 hη0) (Rat.mul_nonneg hWi0 (Rat.mul_nonneg hs20 (Rat.mul_nonneg (Rat.le_of_lt ht0) (Rat.le_of_lt ht0))))
    hHh0 hZc0 hη0 (Rat.mul_nonneg hs20 (Rat.mul_nonneg (Rat.le_of_lt ht0) (Rat.le_of_lt ht0)))
    (Rat.mul_nonneg hWi0 hs20) hs20 (by grind) (Rat.le_refl)
  have he20 := cornerE2_nonneg (Wi*Hη) (Wi*s2) Hh Zc Hη s2 D (Rat.mul_nonneg hWi0 hη0) (Rat.mul_nonneg hWi0 hs20)
    hHh0 hZc0 hη0 hs20
  have hE0 : 0 ≤ cornerE t (Wi*Hη) (Wi*(s2*(t*t))) Hh Zc Hη (s2*(t*t)) D := by
    unfold cornerE
    have hD' : (0 : Rat) ≤ D := Rat.natCast_nonneg
    have q0 := square_nonnegative ((D : Rat)*(t*(Wi*Hη)+Wi*(s2*(t*t))))
    have st := Rat.mul_nonneg hs20 (Rat.mul_nonneg (Rat.le_of_lt ht0) (Rat.le_of_lt ht0))
    have w1 := Rat.mul_nonneg hWi0 st
    have w2 := Rat.mul_nonneg hWi0 hη0
    have q1 := Rat.mul_nonneg hD' w1
    have i0 : 0 ≤ ((D : Rat)*(t*(Wi*Hη)+Wi*(s2*(t*t))))*((D : Rat)*(t*(Wi*Hη)+Wi*(s2*(t*t))))+(D : Rat)*(Wi*(s2*(t*t))) := by grind
    have a1 := Rat.mul_nonneg hZc0 (show (0:Rat) ≤ 2*(Hh*(((D : Rat)*(t*(Wi*Hη)+Wi*(s2*(t*t))))*((D : Rat)*(t*(Wi*Hη)+Wi*(s2*(t*t))))+(D : Rat)*(Wi*(s2*(t*t))))) by
      have := Rat.mul_nonneg hHh0 i0; grind)
    have tη := Rat.mul_nonneg (Rat.le_of_lt ht0) hη0
    have a2 := Rat.mul_nonneg (show (0:Rat) ≤ t*Hη+s2*(t*t) by grind)
      (show (0:Rat) ≤ t*(Hh*((D : Rat)*(Wi*Hη)))+2*(Hh*(((D : Rat)*(t*(Wi*Hη)+Wi*(s2*(t*t))))*((D : Rat)*(t*(Wi*Hη)+Wi*(s2*(t*t))))+(D : Rat)*(Wi*(s2*(t*t))))) by
        have := Rat.mul_nonneg (Rat.le_of_lt ht0) (Rat.mul_nonneg hHh0 (Rat.mul_nonneg hD' w2))
        have := Rat.mul_nonneg hHh0 i0; grind)
    have a3 := Rat.mul_nonneg st hHh0
    exact Rat.mul_nonneg (by grind) (by grind)
  have hrem := remT_le t _ _ Bw (2*Bw*Rr) (2*Bw*VbC Wi Hh Zc Hη D) (2*Bw*Rr) (2*Bw*VbC Wi Hh Zc Hη D)
    (Rat.le_of_lt ht0) ht1 hE0 he20 (by have := hE; grind) hBw
    (by have := Rat.mul_nonneg hBw hRr0; grind) (by have := Rat.mul_nonneg hBw hVb0; grind)
    (by have := Rat.mul_nonneg hBw hRr0; grind) (by have := Rat.mul_nonneg hBw hVb0; grind)
  -- the schedule row and Γ
  have hk := Con.schedule_k H x o hr
  have hrows := Fib.HSchedule.rows (schedP H x o) rfl
  obtain ⟨_, hTt, hNl, _, hNpos, _, _, hTpos, _⟩ :=
    Con.source_link x src hx (compressionBits (H x)) (1/power (reliefExponent (H x))) o hr
  have hN0 : 0<(schedP H x o).N := by show 0<Interface.srcN x; omega
  have hT0 : 0<(schedP H x o).T := by show 0<Interface.srcT x; omega
  have hrow : M+gammaExponent (schedP H x o)+bitLength (schedP H x o).N+2*bitLength (schedP H x o).T ≤
      2*(Con.schedule H x).k := by
    rw [hk]; have := hrows.2.2.2.1; unfold schedP at *; omega
  have hΓ' : t*KC Wi Hh Zc Hη s2 Bw Rr D ≤ GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T := by
    rw [htq]
    exact gamma_row _ M _ _ _ _ _ _ hK hN0 hT0
      (natCast_le_power _ _ (Fib.HSchedule.lt_two_pow_bitLength _))
      (natCast_le_power _ _ (Fib.HSchedule.lt_two_pow_bitLength _)) hrow
  have hΓ := remT_gamma t _ _ Bw _ _ _ _ _ (Rat.le_of_lt ht0) hrem hΓ'
  -- Corollary T
  have hC := corTF_of_expansion F parent left right Lay Bod (refZ fac) (bodZ t fac) (refEta fac) (bodSigma t fac) c0
    hp htL htB hzL hzB hnd hc0 hc0pos hh0 Hgt hHg hR U hU t (Wi*Hη) (Wi*(s2*(t*t))) Hh Zc Hη (s2*(t*t)) D ht0
    hz' hw hZ hB hD (by grind) hHh hZc hη hσ Bw Rr (VbC Wi Hh Zc Hη D) hRr0 hVb0 hRad hVb _ hΓ
  apply corTF_mono_C _ _ _ _ _ _ _ _ hC
  -- t·XC + remT ≤ t·(XC + t·KC) ≤ t·(XC + KC) ≤ 2^(25+2LF)·t
  have hKC0 : 0 ≤ KC Wi Hh Zc Hη s2 Bw Rr D := remK_nonneg _ _ _ _ _ _ he20 hBw
    (by have := Rat.mul_nonneg hBw hRr0; grind) (by have := Rat.mul_nonneg hBw hVb0; grind)
    (by have := Rat.mul_nonneg hBw hRr0; grind) (by have := Rat.mul_nonneg hBw hVb0; grind)
  have k1 : t*KC Wi Hh Zc Hη s2 Bw Rr D ≤ KC Wi Hh Zc Hη s2 Bw Rr D := by
    have := Rat.mul_le_mul_of_nonneg_right ht1 hKC0; grind
  have k2 := Rat.mul_le_mul_of_nonneg_left (show XC Wi Hh Zc Hη Bw Rr D+t*KC Wi Hh Zc Hη s2 Bw Rr D ≤
    power (25+2*bitLength (1799+2*(schedP H x o).N)) by grind) (Rat.le_of_lt ht0)
  have k3 : t*((2*Bw*VbC Wi Hh Zc Hη D)*(2*Bw*Rr)+(2*Bw*Rr)*(2*Bw*VbC Wi Hh Zc Hη D)) = t*XC Wi Hh Zc Hη Bw Rr D := rfl
  have k4 : remK (cornerE2 (Wi*Hη) (Wi*s2) Hh Zc Hη s2 D) Bw (2*Bw*Rr) (2*Bw*VbC Wi Hh Zc Hη D) (2*Bw*Rr)
    (2*Bw*VbC Wi Hh Zc Hη D)=KC Wi Hh Zc Hη s2 Bw Rr D := rfl
  rw [k4] at hrem
  grind

end ConvexUnfolding.SectionI.TheoremT
