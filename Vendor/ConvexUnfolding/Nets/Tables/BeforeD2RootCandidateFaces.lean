module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootCandidateTable
public import ConvexUnfolding.Nets.Fibers.CutTree
public import ConvexUnfolding.Nets.Fibers.Star
public import ConvexUnfolding.Nets.Fibers.RefG4
public import ConvexUnfolding.Nets.Heights.Nondegenerate
public import ConvexUnfolding.Nets.Heights.CoeffHeight
public import ConvexUnfolding.Nets.Tables.RootFixedStrain

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The two oriented upper faces at every allowed root cut
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.RootCutGeometry

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.MaskPermutation ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionC.DyadicBounds

theorem candidate_geometry (N c y : Nat) (hc : c=0 ∨ c=1 ∨ c=2) (hy : y ∈ G4.candidates c) :
    10 ≤ y ∧ y < 217 ∧ y ∈ ST.nbAll N c ∧ c ∈ DF.nbF y ∧
    0 < sq (sub (G4.pt y) (G4.pt c)) ∧ sq (sub (G4.pt y) (G4.pt c)) < 32 ∧
    1/power 150 < tableArea (DF.lfE c y) ∧ 1/power 150 < tableArea (DF.lfE y c) := by
  obtain ⟨a,b,n,u,v,l,r⟩ := candidate_table c y hc hy
  have hsmall : c < 3 := by omega
  refine ⟨a,b,?_,n,u,v,l,r⟩
  simpa only [ST.nbAll,hsmall,ite_true] using ST.fixed_to_root N y c a b n hsmall

theorem candidate_face_indices (N c y : Nat) (hc : c=0 ∨ c=1 ∨ c=2) (hy : y ∈ G4.candidates c) :
    ST.lfR N c y = DF.lfE c y + (2*N+1) ∧ ST.lfR N y c = DF.lfE y c + (2*N+1) ∧
      DF.lfE c y < 561 ∧ DF.dirIn (F0 (DF.lfE c y)) c y = true ∧
      DF.lfE y c < 561 ∧ DF.dirIn (F0 (DF.lfE y c)) y c = true ∧ DF.lfE c y ≠ DF.lfE y c := by
  obtain ⟨ha,hb,_,hm,_⟩ := candidate_geometry N c y hc hy
  obtain ⟨hr,hd,hl,he,hn⟩ := (DF.fixed_disk y ha hb).2.2.2.2 c hm
  refine ⟨?_,?_,hl,he,hr,hd,Ne.symm hn⟩
  · rw [ST.lfR_eq N c y (by omega), DF.lfN, DF.lfP_fixed N _ c y (by omega) (by omega) (by omega)]
    omega
  · rw [ST.lfR_eq N y c (by omega), DF.lfN, DF.lfP_fixed N _ y c (by omega) (by omega) (by omega)]
    omega

theorem upper_face_unshifted (N q : Nat) (hq : q < 561) : (extFaces N).getD q (0,0,0)=F0 q := by
  have hh := (upper_spec q (by omega)).mp hq
  rw [Ext.extFaces_getD N q (by omega)]
  change SectionC.HistoryPlan.mapLabels (sh N) (F0 q)=F0 q
  rcases h : F0 q with ⟨a,b,d⟩
  try rw [h] at hh
  exact Prod.ext (Ext.sourceShift_small N a hh.1)
    (Prod.ext (Ext.sourceShift_small N b hh.2.1) (Ext.sourceShift_small N d hh.2.2))

theorem upper_reference_area (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (f : Nat) (hf : f<561) :
    orient (refP o (F0 f).1) (refP o (F0 f).2.1) (refP o (F0 f).2.2) = tableArea f := by
  obtain ⟨a,b,c⟩ := (upper_spec f (by omega)).mp hf
  rw [RG4.refP_pt _ _ _ hx _ href _ a, RG4.refP_pt _ _ _ hx _ href _ b,
    RG4.refP_pt _ _ _ hx _ href _ c]
  rfl

open ConvexUnfolding.SectionI.Fib.CP ConvexUnfolding.SectionI.TheoremT

theorem body_oriented_of_area (F : Nat) (Bod Lay : Nat → Triangle Rat)
    (U : Nat → Fin 3 → Point Rat) (C Γ : Rat) (hcor : CorTF F Bod Lay U (AdmW 4) C Γ)
    (f : Nat) (hf : f<F) (s : P3) (hs : Perm3 s)
    (ha : C < orient (pt (Lay f) s).a (pt (Lay f) s).b (pt (Lay f) s).c) :
    0 < orient (pt (Bod f) s).a (pt (Bod f) s).b (pt (Bod f) s).c := by
  have area (A : Nat → Triangle Rat) :
      Dval A f f (place s H2W.e0) (place s H2W.e1) (place s H2W.e2) =
        orient (pt (A f) s).a (pt (A f) s).b (pt (A f) s).c := by
    rw [H2W.dval_orient, ← carry_pt _ _ hs, ← carry_pt _ _ hs, ← carry_pt _ _ hs,
      H2W.carry_e0,H2W.carry_e1,H2W.carry_e2]
  obtain ⟨h0,h1,h2⟩ := CT.admW_e 4 (by decide)
  rw [← area Bod]
  apply hcor.1 f f _ _ _ hf hf (admW_place 4 s _ hs h0) (admW_place 4 s _ hs h1)
    (admW_place 4 s _ hs h2)
  rwa [area Lay]

/-- The smaller cut coefficient controls the full area and both endpoint weights. -/
theorem candidate_side_margins (C lam v : Rat) (hlam : 0<lam) (hlam' : lam<1/2)
    (hC : C<lam*(1/power 150)) (hv : 1/power 150 < v) :
    C<v ∧ C<lam*v ∧ C<(1-lam)*v := by
  have hp : (0 : Rat)<1/power 150 := Scores.div_pos' (by decide) (power_pos _)
  have h0 : 0<v := by grind
  have h1 := Rat.mul_lt_mul_of_pos_left hv hlam
  have h2 := Rat.mul_le_mul_of_nonneg_right (show lam≤1-lam by grind) (Rat.le_of_lt h0)
  have h3 := Rat.mul_le_mul_of_nonneg_right (show lam≤1 by grind) (Rat.le_of_lt h0)
  grind

end ConvexUnfolding.SectionK.RootCutGeometry

#print axioms ConvexUnfolding.SectionK.RootCutGeometry.candidate_geometry
#print axioms ConvexUnfolding.SectionK.RootCutGeometry.candidate_face_indices
