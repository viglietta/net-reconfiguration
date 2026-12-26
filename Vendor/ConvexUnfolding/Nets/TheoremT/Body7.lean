module

public import ConvexUnfolding.Nets.TheoremT.SignedDischarge
public import ConvexUnfolding.Nets.TheoremT.RadiusRows

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Corollary T for both face sides, every corner order, and tree-sized radius
The facet, determinant, and edge bounds are derived. The remaining geometry
premises identify a reference development and its first-order field. The count
premise is deliberately independent of the EFacet representation; a concrete
mask supplies it from its mesh face count and traversal length.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionI

theorem body7_depth_bound (H : Interface.W → Nat) (x : Interface.W)
    (o : SectionD.BinarySourceAssembly.Output) (F : Nat) (hcount : F ≤ 1798+2*Interface.srcN x) :
    F-1 < 2^bitLength (1799+2*(schedP H x o).N) := by
  have h := Fib.HSchedule.lt_two_pow_bitLength (1799+2*(schedP H x o).N)
  have hn : (schedP H x o).N=Interface.srcN x := rfl
  rw [hn] at h ⊢
  omega

theorem corT_con_body7 (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3) (Lay Bod : Nat → Triangle Rat) (c0 : Point Rat)
    (Hgt : Nat → Fin 3 → Rat) (U : Nat → Fin 3 → Point Rat) (fac : Nat → LiteralStellarBirth.EFacet)
    (ord : Nat → Order) (flip : Nat → Bool)
    (hF : 0<F) (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (htB : TreeGlued F parent left right Bod)
    (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hc0 : cmul c0 (hingeVec Bod 0)=hingeVec Lay 0) (hc0pos : 0<sq c0) (hh0 : 0<n1 (hingeVec Lay 0))
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i))
    (hU : FirstOrderField F parent left right Lay Hgt U)
    (hfac : ∀ i, i<F → fac i ∈ o.facets)
    (hcount : F ≤ 1798+2*Interface.srcN x)
    (hzL : ∀ i, i<F → HasRatio (Lay i) (refZ7 fac ord flip i))
    (hzB : ∀ i, i<F → HasRatio (Bod i) (bodZ7 (tSched H x) fac ord flip i))
    (hsq : ∀ i, i<F → sq (hingeVec Lay i)=sq (faceU (permValue (ord i) ((fac i).value 0))))
    (hHa : ∀ i, i<F → faceA (permValue (ord i) ((fac i).value 0))=Hgt i 1-Hgt i 0 ∧
      faceB (permValue (ord i) ((fac i).value 0))=Hgt i 2-Hgt i 0)
    (Rr Bw : Rat) (hBw : 0 ≤ Bw) (hBw4 : Bw ≤ 4)
    (hRr : Rr ≤ 16*power (bitLength (1799+2*(schedP H x o).N)))
    (hRad : ∀ i, i<F → n1 (Lay i).a ≤ Rr ∧ n1 (Lay i).b ≤ Rr ∧ n1 (Lay i).c ≤ Rr) :
    CorTF F Bod Lay U (AdmW Bw)
      (tSched H x*(XCO4 16 Bw Rr (F-1) o+
        GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T))
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T) := by
  have hbox := fun i (hi : i<F) => perm_facet_box H x src hx o hr (fac i) (hfac i hi) (ord i)
  have hS := fun i (hi : i<F) => (perm_facet_bits H x src hx o hr (fac i) (hfac i hi) (ord i)).2
  have hHh : ∀ i, i<F → n1 (hingeVec Lay i) ≤ 16 := fun i hi =>
    n1_le_16_of_sq _ _ (hsq i hi) (hbox i hi).1
  have hD : ∀ i, i<F → (anc parent i i).length ≤ F-1 := fun i hi =>
    Nat.le_trans (anc_length_le parent i i) (by omega)
  have hDL := body7_depth_bound H x o F hcount
  have hRr0 : 0 ≤ Rr := Rat.le_trans (n1_nonneg _) (hRad 0 hF).1
  have h960 : 60*(16:Rat) ≤ power 100 := by
    have h := power_mono 10 100 (by omega)
    have e : power 10=1024 := by decide
    grind
  exact corT_con_body7_gen H x src hx o hr F parent left right Lay Bod c0 Hgt U fac ord flip hF hp htL htB
    hnd hc0 hc0pos hh0 hHg hU hfac hzL hzB hsq hHa
    (SminC4 o) (SminC4_pos o) hS (SminC4_ge o) 16 (by decide) h960
    (fun i hi => by have := (hbox i hi).1; grind)
    (fun i hi => by have := (hbox i hi).2.1; grind)
    (fun i hi => by have := (hbox i hi).2.2.1; grind)
    (fun i hi => by have := (hbox i hi).2.2.2; grind)
    hHh Rr Bw (F-1) hBw hD hRad
    (231+100*Con.Cp o+6*bitLength (1799+2*(schedP H x o).N))
    (77+30*Con.Cp o+3*bitLength (1799+2*(schedP H x o).N))
    (row1_K7 o Bw Rr (F-1) _ hBw hBw4 hRr0 hRr (depth_power _ _ hDL)) (row1_sched H x o)
    (row2_K7 o Bw Rr (F-1) _ hBw hBw4 hRr0 hRr (depth_power _ _ hDL)) (row2_det7 H x o)

#print axioms corT_con_body7
end ConvexUnfolding.SectionJ.TheoremT
