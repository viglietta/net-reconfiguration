module

public import ConvexUnfolding.Nets.Tables.H1FieldCurvature
public import ConvexUnfolding.Nets.Tables.H1SignedFrame
public import ConvexUnfolding.Nets.Tables.H1EdgeSide
public import ConvexUnfolding.Nets.Unfoldings.SourceCutCorners
public import ConvexUnfolding.Nets.Tables.BeforeD2RootCandidateFaces

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The side reserves and cyclic orders used in the two local witnesses.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.CP
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.Interface (W)

theorem h1_signed_ept (eps : Rat) (p q : Point Rat) (l : Rat) :
    Hol.ept (h1Signed eps p) (h1Signed eps q) l=h1Signed eps (Hol.ept p q l) := by
  apply Prod.ext <;> simp only [h1Signed,Hol.ept] <;> grind

private theorem h1_lt_of_lt_le (a b c : Rat) (h : a<b) (k : b≤c) : a<c := by grind only

theorem h1_local_area (x : W) (A : Rat) (hA : 1/power 338≤A) (C : Rat) (hC : C<TheoremT.sideGap x) :
    C<A ∧ C<h1EdgeLambda*A ∧ C<(1-h1EdgeLambda)*A := by
  have h := h1_edge_side_reserve x A hA
  have hn : 0≤A := Rat.le_trans (radius_nonneg _) hA
  have hle := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt h1_edge_lambda_unit.2) hn
  rw [Rat.one_mul] at hle
  exact ⟨h1_lt_of_lt_le _ _ _ hC (Rat.le_trans h.1 hle),
    h1_lt_of_lt_le _ _ _ hC h.1,h1_lt_of_lt_le _ _ _ hC h.2⟩

theorem h1_left_directed (x y : Nat) (h : h1LeftFace x y<templateFaces.length) :
    DF.dirIn (h1FaceAt (h1LeftFace x y)) x y=true := by
  change h1Directed (templateFaces.getD (h1LeftFace x y) (0,0,0)) x y=true
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.findIdx_getElem (xs:=templateFaces) (p:=fun t => h1Directed t x y) (w:=h)

theorem h1_local_directed_order (t : Nat × Nat × Nat) (a b : Nat) (h : DF.dirIn t a b = true) :
    ∃ ord : Order, SourceCut.cyclicOrder ord ∧ Labels.labelAt t ord.first = a ∧
      Labels.labelAt t ord.second = b := by
  simp only [DF.dirIn, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h|h)|h
  · exact ⟨.abc,Or.inl rfl,h.1,h.2⟩
  · exact ⟨.bca,Or.inr (Or.inl rfl),h.1,h.2⟩
  · exact ⟨.cab,Or.inr (Or.inr rfl),h.1,h.2⟩

theorem h1_local_faces_distinct (z : Nat) (hz : IsHelper z) (w : Nat) (hw : w∈h1Neighbours z) :
    h1LeftFace z w≠h1LeftFace w z := by
  have hh := List.all_eq_true.mp h1NeighbourChecks z (List.mem_range'_1.mpr ⟨hz.1,hz.2⟩)
  simp only [h1NeighbourCheck,Bool.and_eq_true,List.all_eq_true] at hh
  have hi := (hh.2 w hw).2
  simp only [h1IncidenceCheck,Bool.and_eq_true,decide_eq_true_eq] at hi
  intro he
  exact hi.1.1.1.1.2 (congrArg (fun k => templateFaces.getD k (0,0,0)) he)


end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_local_area
