module

public import ConvexUnfolding.Nets.TheoremT.FullDischarge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Full body7 expansion and positive physical normalization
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
  ConvexUnfolding.SectionI.H1Cert.Hub

/-- The schedule leaves at least one half of the leading determinant coefficient. -/
theorem body7_root_coefficient (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat) (f : LiteralStellarBirth.EFacet) (ord : Order)
    (hf : f∈o.facets)
    (hsq : sq (hingeVec Lay 0)=sq (faceU (permValue ord (f.value 0))))
    (hHa : faceA (permValue ord (f.value 0))=Hgt 0 1-Hgt 0 0) :
    0≤kappaRoot Lay Hgt ∧ tSched H x*kappaRoot Lay Hgt≤(1:Rat)/2 := by
  let C := Con.Cp o
  let k := (Con.schedule H x).k
  let t := tSched H x
  have hS := (perm_facet_bits H x src hx o hr f hf ord).2
  have hA := (perm_facet_box H x src hx o hr f hf ord).2.2.1
  have hS0 : 0<sq (hingeVec Lay 0) := by
    have hp := SminC4_pos o
    rw [hsq]
    grind
  have hKap0 : 0≤kappaRoot Lay Hgt := div_nonneg2 _ _ (square_nonnegative _) hS0
  have hKap : kappaRoot Lay Hgt*sq (hingeVec Lay 0)=
      faceA (permValue ord (f.value 0))*faceA (permValue ord (f.value 0)) := by
    have hc := Rat.inv_mul_cancel (sq (hingeVec Lay 0)) (show sq (hingeVec Lay 0)≠0 by grind)
    unfold kappaRoot
    rw [← hHa]
    simp only [Rat.div_def]
    grind
  have hA2 : faceA (permValue ord (f.value 0))*faceA (permValue ord (f.value 0))≤64 := by
    have hab := abs_mul_le_of _ _ 8 8 hA hA
    have hl := le_abs (faceA (permValue ord (f.value 0))*faceA (permValue ord (f.value 0)))
    grind
  have hPC := power_pos (4*C)
  have hSC : 1≤sq (hingeVec Lay 0)*power (4*C) := by
    rw [← hsq] at hS
    change 1/power (4*C)≤sq (hingeVec Lay 0) at hS
    have hmul := Rat.mul_le_mul_of_nonneg_right hS (Rat.le_of_lt hPC)
    have hc := Rat.inv_mul_cancel (power (4*C)) (show power (4*C)≠0 by grind)
    simp only [Rat.div_def,Rat.one_mul] at hmul
    grind
  have hKapBound : kappaRoot Lay Hgt≤256*power (4*C) := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left hSC hKap0
    rw [← Rat.mul_assoc,hKap,Rat.mul_one] at hm1
    have hm2 := Rat.mul_le_mul_of_nonneg_right hA2 (Rat.le_of_lt hPC)
    have h64 := Rat.le_trans hm1 hm2
    grind
  have hsf := Val.schedule_facts H x o hr
  have hk : 296*C≤k := Nat.le_trans (Nat.mul_le_mul_left 296 (Con.Cp_le_Cv o)) hsf.2
  have h100 : 100≤2*k := by omega
  have hpk : power (9+4*C)≤power (2*k) := power_mono _ _ (by omega)
  rw [power_add,show power 9=512 by decide] at hpk
  have htq : t=1/power (2*k) := PropW.squeeze_sq _
  have ht0 : 0<t := by
    rw [htq,Rat.div_def,Rat.one_mul]
    exact Rat.inv_pos.mpr (power_pos _)
  have htp : t*power (2*k)=1 := by
    rw [htq,Rat.div_def,Rat.one_mul]
    exact Rat.inv_mul_cancel _ (show power (2*k)≠0 by have := power_pos (2*k); grind)
  have hm1 := Rat.mul_le_mul_of_nonneg_left hpk (Rat.le_of_lt ht0)
  have hm2 := Rat.mul_le_mul_of_nonneg_left hKapBound (Rat.le_of_lt ht0)
  exact ⟨hKap0,by change t*kappaRoot Lay Hgt≤(1:Rat)/2; grind⟩

theorem thmT_con_body7 (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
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
    0<1-tSched H x*kappaRoot Lay Hgt ∧
    0<(1-tSched H x*kappaRoot Lay Hgt)/sq c0 ∧ 0<tSched H x/sq c0 ∧
    ThmTF F (normalDev c0 Bod Lay) Lay U (AdmW Bw)
      (1-tSched H x*kappaRoot Lay Hgt) (tSched H x)
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T) ∧
    ThmTF F Bod Lay U (AdmW Bw)
      ((1-tSched H x*kappaRoot Lay Hgt)/sq c0) (tSched H x/sq c0)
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
  have hFull := thmT_con_body7_gen H x src hx o hr F parent left right Lay Bod c0 Hgt U fac ord flip hF hp htL htB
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
  have hκ := body7_root_coefficient H x src hx o hr Lay Hgt (fac 0) (ord 0) (hfac 0 hF)
    (hsq 0 hF) (hHa 0 hF).1
  have hs : 0<1-tSched H x*kappaRoot Lay Hgt := by grind
  have ht : 0<tSched H x := by
    rw [show tSched H x=1/power (2*(Con.schedule H x).k) from PropW.squeeze_sq _,Rat.div_def,Rat.one_mul]
    exact Rat.inv_pos.mpr (power_pos _)
  have hinv := Rat.inv_pos.mpr hc0pos
  have hs' : 0<(1-tSched H x*kappaRoot Lay Hgt)/sq c0 := by
    rw [Rat.div_def]
    exact Rat.mul_pos hs hinv
  have ht' : 0<tSched H x/sq c0 := by
    rw [Rat.div_def]
    exact Rat.mul_pos ht hinv
  exact ⟨hs,hs',ht',hFull,thmTF_unnormalize F c0 Bod Lay U Bw _ _ _ hc0pos hFull⟩

#print axioms body7_root_coefficient
#print axioms thmT_con_body7
end ConvexUnfolding.SectionJ.TheoremT
