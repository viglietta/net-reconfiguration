module

public import ConvexUnfolding.Nets.Tables.H1LocalCommon
public import ConvexUnfolding.Nets.Tables.H1HubCrossing

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

A fired hub gives a transverse crossing of template faces 2 and 38.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.CP
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.Interface (W)

theorem h1_local_hub_overlap (input : W) (Y : Nat → Triangle Rat) (p : Nat → Point Rat)
    (u : Nat → Nat → Point Rat) (eps C Γ : Rat)
    (hT : CorTF templateFaces.length Y (fun f => mapTriangle (h1Signed eps) (h1FaceTriangle p f))
      (fun f k => h1Signed eps (u f (HGT.corner (h1FaceAt f) k.val))) (AdmW 4) C Γ)
    (hA : ∀ f∈templateFaces, 1/power 338≤orient (h1Signed eps (p f.1))
      (h1Signed eps (p f.2.1)) (h1Signed eps (p f.2.2)))
    (hC : C<TheoremT.sideGap input)
    (hfar : TheoremT.sideGap input≤orient (h1Signed eps (p 3)) (h1Signed eps (p 4)) (h1Signed eps (p 14)))
    (h4 : Γ < -(eps*det (sub (p 4) (p 3)) (sub (u 38 3) (u 2 3))))
    (h14 : Γ < -(eps*det (sub (p 14) (p 3)) (sub (u 38 3) (u 2 3)))) :
    OverlapWitness templateFaces.length Y := by
  let A := fun z => h1Signed eps (p z)
  let Lay := fun f => mapTriangle (h1Signed eps) (h1FaceTriangle p f)
  let V := fun f (k : Fin 3) => h1Signed eps (u f (HGT.corner (h1FaceAt f) k.val))
  let sig := sig2 2 38 (1,2,0) (0,1,2)
  have hp := sig2_perm 2 38 (1,2,0) (0,1,2) (by decide) (by decide)
  have hT' := corTF_pt _ Y Lay V _ C Γ hT sig hp (admW_place 4)
  have p2 : pX sig Lay 2=⟨A 4,A 3,A 0⟩ := rfl
  have p38 : pX sig Lay 38=⟨A 3,A 14,A 15⟩ := rfl
  have u2 : pV sig V 2 1=h1Signed eps (u 2 3) := rfl
  have u38 : pV sig V 38 0=h1Signed eps (u 38 3) := rfl
  have a2 := (h1_local_area input _ (hA (0,4,3) (by decide +kernel)) C hC).1
  have a38 := (h1_local_area input _ (hA (3,14,15) (by decide +kernel)) C hC).1
  obtain ⟨h0,h1,h2⟩ := CT.admW_e 4 (by decide)
  apply overlap_pt _ Y sig hp
  apply h1_hub_crossing_rows _ _ _ _ _ C Γ hT' 2 38 (by decide +kernel) (by decide +kernel) (by decide) h0 h1 h2
  · rw [p2,p38]
  · rw [p2]
    have cyc : orient (A 4) (A 3) (A 0)=orient (A 0) (A 4) (A 3) := by unfold orient; grind
    exact cyc.symm ▸ a2
  · rw [p38]; exact a38
  · rw [p2,p38]; grind only
  · rw [p2,p38,u2,u38]
    simpa only [A,h1_signed_sub,h1_signed_det] using h4
  · rw [p38,u2,u38]
    simpa only [A,h1_signed_sub,h1_signed_det] using h14


end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_local_hub_overlap
