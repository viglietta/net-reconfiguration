module

public import ConvexUnfolding.Nets.TheoremT.Body7
public import ConvexUnfolding.Nets.Guards.HubWitness
public import ConvexUnfolding.Nets.Fibers.CutPerm

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Full Theorem T, normalization, and corner-order transport
The full error inequality is obtained directly from theoremT_FHT. Dividing by
the positive squared root similarity scales both the leading coefficient and
the height parameter, leaving the relative error coefficient unchanged.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionI.PropW
  ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.H1Cert.Hub
  ConvexUnfolding.SectionI

theorem thmTF_of_expansion (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (Lay Bod : Nat → Triangle Rat) (z z' η σ : Nat → Point Rat) (c0 : Point Rat)
    (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (htB : TreeGlued F parent left right Bod)
    (hzL : ∀ i, i<F → HasRatio (Lay i) (z i)) (hzB : ∀ i, i<F → HasRatio (Bod i) (z' i))
    (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hc0 : cmul c0 (hingeVec Bod 0)=hingeVec Lay 0) (hh0 : 0<n1 (hingeVec Lay 0))
    (Hgt : Nat → Fin 3 → Rat)
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i))
    (hR : ∀ i, i<F → RatioEqs (z i) (η i) (hingeVec Lay i) (Hgt i 0) (Hgt i 1) (Hgt i 2))
    (U : Nat → Fin 3 → Point Rat) (hU : FirstOrderField F parent left right Lay Hgt U)
    (t Z B Hh Zc Hη Hσ : Rat) (D : Nat) (ht : 0<t)
    (hz' : ∀ i, i<F → z' i=add (add (z i) (smul t (η i))) (σ i))
    (hw : ∀ i, 0<i → i<F → sq (wf parent left right z i)≠0)
    (hZ : ∀ j, n1 (zetaF F parent left right z η j) ≤ Z) (hB : ∀ j, n1 (zetaF F parent left right z σ j) ≤ B)
    (hD : ∀ i, i<F → (anc parent i i).length ≤ D) (hsmall : (D : Rat)*(t*Z+B) ≤ 1)
    (hHh : ∀ i, i<F → n1 (hingeVec Lay i) ≤ Hh) (hZc : ∀ i, i<F → ∀ k, n1 (cornerZ (z i) k) ≤ Zc)
    (hη : ∀ i, i<F → n1 (η i) ≤ Hη) (hσ : ∀ i, i<F → n1 (σ i) ≤ Hσ)
    (Bw Rr Vb : Rat) (hRr : 0 ≤ Rr) (hVb0 : 0 ≤ Vb)
    (hRad : ∀ i, i<F → n1 (Lay i).a ≤ Rr ∧ n1 (Lay i).b ≤ Rr ∧ n1 (Lay i).c ≤ Rr)
    (hVb : ∀ i, i<F → ∀ k, n1 (tfield F parent left right Lay z η i k) ≤ Vb)
    (Γ : Rat)
    (hΓ : remT t (cornerE t Z B Hh Zc Hη Hσ D) Bw (2*Bw*Rr) (2*Bw*Vb) (2*Bw*Rr) (2*Bw*Vb) ≤ Γ*t) :
    ThmTF F (normalDev c0 Bod Lay) Lay U (AdmW Bw) (1-t*kappaRoot Lay Hgt) t Γ := by
  have hVt : ∀ i, i<F → n1 (cornerTri (tfield F parent left right Lay z η) i).a ≤ Vb ∧
      n1 (cornerTri (tfield F parent left right Lay z η) i).b ≤ Vb ∧
      n1 (cornerTri (tfield F parent left right Lay z η) i).c ≤ Vb :=
    fun i hi => ⟨hVb i hi 0, hVb i hi 1, hVb i hi 2⟩
  intro f g wa wb wc hf hg ha hb hc
  have hT := theoremT_FHT F parent left right Lay Bod z z' η σ c0 hp htL htB hzL hzB hnd hc0 hh0 Hgt hHg hR U hU
    t Z B Hh Zc Hη Hσ D (Rat.le_of_lt ht) hz' hw hZ hB hD hsmall hHh hZc hη hσ f g hf hg wa wb wc ha.1 hb.1 hc.1
    Bw (2*Bw*Rr) (2*Bw*Vb) (2*Bw*Rr) (2*Bw*Vb) ha.2 hb.2 hc.2
    (radius_bounds _ _ wb wa Rr Bw (hRad f hf) (hRad f hf) hb.2 ha.2 hRr)
    (radius_bounds _ _ wb wa Vb Bw (hVt f hf) (hVt f hf) hb.2 ha.2 hVb0)
    (radius_bounds _ _ wc wa Rr Bw (hRad g hg) (hRad f hf) hc.2 ha.2 hRr)
    (radius_bounds _ _ wc wa Vb Bw (hVt g hg) (hVt f hf) hc.2 ha.2 hVb0)
  exact Rat.le_trans hT hΓ

/-- The full inequality in the actual candidate frame. -/
theorem thmTF_unnormalize (F : Nat) (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat)
    (U : Nat → Fin 3 → Point Rat) (Bw s t Γ : Rat) (hc0 : 0<sq c0)
    (h : ThmTF F (normalDev c0 Bod Lay) Lay U (AdmW Bw) s t Γ) :
    ThmTF F Bod Lay U (AdmW Bw) (s/sq c0) (t/sq c0) Γ := by
  intro f g wa wb wc hf hg ha hb hc
  have hT := h f g wa wb wc hf hg ha hb hc
  rw [Dval_normal c0 Bod Lay f g wa wb wc ha.1 hb.1 hc.1] at hT
  have hinv : 0 ≤ (sq c0)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hc0)
  have hcancel := Rat.mul_inv_cancel (sq c0) (show sq c0≠0 by grind)
  have he : Dval Bod f g wa wb wc-(s/sq c0)*Dval Lay f g wa wb wc-(t/sq c0)*D1val Lay U f g wa wb wc=
      (sq c0*Dval Bod f g wa wb wc-s*Dval Lay f g wa wb wc-t*D1val Lay U f g wa wb wc)*(sq c0)⁻¹ := by
    simp only [Rat.div_def]
    grind
  rw [he]
  have habs := abs_mul_le (sq c0*Dval Bod f g wa wb wc-s*Dval Lay f g wa wb wc-t*D1val Lay U f g wa wb wc) ((sq c0)⁻¹)
  rw [Rat.abs_of_nonneg hinv] at habs
  have hmul := Rat.mul_le_mul_of_nonneg_right hT hinv
  simp only [Rat.div_def]
  grind

/-- The same corner permutation must be applied to geometry and field. -/
theorem thmTF_permute (F : Nat) (Bod Lay : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (Bw s t Γ : Rat) (h : ThmTF F Bod Lay U (AdmW Bw) s t Γ)
    (sig : Nat → Fib.CP.P3) (hsig : ∀ f, Fib.CP.Perm3 (sig f)) :
    ThmTF F (Fib.CP.pX sig Bod) (Fib.CP.pX sig Lay) (Fib.CP.pV sig U) (AdmW Bw) s t Γ := by
  intro f g wa wb wc hf hg ha hb hc
  rw [Fib.CP.Dval_pt sig Bod f g (hsig f) (hsig g), Fib.CP.Dval_pt sig Lay f g (hsig f) (hsig g),
    Fib.CP.D1val_pt sig Lay U f g (hsig f) (hsig g)]
  exact h f g _ _ _ hf hg (Fib.CP.admW_place Bw _ wa (hsig f) ha)
    (Fib.CP.admW_place Bw _ wb (hsig f) hb) (Fib.CP.admW_place Bw _ wc (hsig g) hc)

#print axioms thmTF_of_expansion
#print axioms thmTF_unnormalize
#print axioms thmTF_permute
end ConvexUnfolding.SectionJ.TheoremT
