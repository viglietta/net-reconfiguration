module

public import ConvexUnfolding.Nets.TheoremT.MetricRatios

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The first-order field for the signed reference development
The field is constructed by the inherited tfield/dilation theorem from the
actual reference heights. No row correctness is assumed.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionC ConvexUnfolding.MaskPermutation

/-- Out-of-range records have parent zero, so the well-founded bound is total. -/
theorem input_parent_lt (input : DeterministicTreeChecker.Input) (hv : DeterministicTreeChecker.InputValid input)
    (i : Nat) (hi : 0<i) : DeterministicTreeChecker.parent input i<i := by
  by_cases h : i<input.length
  · exact (hv.2.2 i hi h).1
  · unfold DeterministicTreeChecker.parent DeterministicTreeChecker.record
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    exact hi

theorem hinge_sq_ne (q : Triangle Rat) (hn : Nondegenerate q) : sq (sub q.b q.a)≠0 := by
  have hp := sq_pos_of_det_ne (sub q.b q.a) (sub q.c q.a) hn
  grind

theorem hinge_n1_pos (q : Triangle Rat) (hn : Nondegenerate q) : 0<n1 (sub q.b q.a) := by
  have hs := hinge_sq_ne q hn
  have hsn := sq_nonneg' (sub q.b q.a)
  by_cases hp : 0<n1 (sub q.b q.a)
  · exact hp
  · have hb := sq_le_P (sub q.b q.a) 0 (by grind)
    grind

theorem root_factor_positive (Bod Lay : Nat → Triangle Rat)
    (hb : Nondegenerate (Bod 0)) (hl : Nondegenerate (Lay 0)) :
    cmul (rootFactor Bod Lay) (hingeVec Bod 0)=hingeVec Lay 0 ∧ 0<sq (rootFactor Bod Lay) := by
  have hbs : sq (hingeVec Bod 0)≠0 := hinge_sq_ne _ hb
  have hls : sq (hingeVec Lay 0)≠0 := hinge_sq_ne _ hl
  have hs := rootFactor_spec Bod Lay hbs
  refine ⟨hs, ?_⟩
  have he := congrArg sq hs
  rw [sq_cmul] at he
  have h0 := sq_nonneg' (rootFactor Bod Lay)
  grind

theorem signed_ratioEquations (F : Nat) (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat)
    (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order) (flip : Nat → Bool)
    (hd : ∀ i, i<F → det (faceU (permValue (ord i) ((fac i).value 0)))
      (faceV (permValue (ord i) ((fac i).value 0)))≠0)
    (hsq : ∀ i, i<F → sq (hingeVec Lay i)=sq (faceU (permValue (ord i) ((fac i).value 0))))
    (hH : ∀ i, i<F → faceA (permValue (ord i) ((fac i).value 0))=Hgt i 1-Hgt i 0 ∧
      faceB (permValue (ord i) ((fac i).value 0))=Hgt i 2-Hgt i 0) :
    ∀ i, i<F → RatioEqs (refZ7 fac ord flip i) (refEta7 fac ord flip i)
      (hingeVec Lay i) (Hgt i 0) (Hgt i 1) (Hgt i 2) := by
  intro i hi
  have hs := sq_pos_of_det_ne _ _ (hd i hi)
  have h := absRatioEqs (faceU (permValue (ord i) ((fac i).value 0)))
    (faceV (permValue (ord i) ((fac i).value 0))) (hingeVec Lay i) (Hgt i 0)
    (faceA (permValue (ord i) ((fac i).value 0))) (faceB (permValue (ord i) ((fac i).value 0)))
    (by grind) (hd i hi) (hsq i hi)
  have hh := ratioEqs_signMap (flip i) _ _ (hingeVec Lay i) (hingeVec Lay i) _ _ _ rfl h
  have e1 : Hgt i 0+faceA (permValue (ord i) ((fac i).value 0))=Hgt i 1 := by have := (hH i hi).1; grind
  have e2 : Hgt i 0+faceB (permValue (ord i) ((fac i).value 0))=Hgt i 2 := by have := (hH i hi).2; grind
  rw [e1,e2] at hh
  exact hh

/-- A field on the raw tree, with its actual height strain. -/
theorem signed_firstOrder_exists (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat)
    (fac : Nat → LiteralStellarBirth.EFacet) (ord : Nat → Order) (flip : Nat → Bool)
    (hF : 0<F) (hp : ∀ i, 0<i → parent i<i) (ht : TreeGlued F parent left right Lay)
    (hn : ∀ i, i<F → Nondegenerate (Lay i))
    (hz : ∀ i, i<F → HasRatio (Lay i) (refZ7 fac ord flip i))
    (hd : ∀ i, i<F → det (faceU (permValue (ord i) ((fac i).value 0)))
      (faceV (permValue (ord i) ((fac i).value 0)))≠0)
    (hsq : ∀ i, i<F → sq (hingeVec Lay i)=sq (faceU (permValue (ord i) ((fac i).value 0))))
    (hH : ∀ i, i<F → faceA (permValue (ord i) ((fac i).value 0))=Hgt i 1-Hgt i 0 ∧
      faceB (permValue (ord i) ((fac i).value 0))=Hgt i 2-Hgt i 0)
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i)) :
    ∃ U : Nat → Fin 3 → Point Rat, FirstOrderField F parent left right Lay Hgt U := by
  have hR := signed_ratioEquations F Lay Hgt fac ord flip hd hsq hH
  have hw : ∀ i, 0<i → i<F → sq (wf parent left right (refZ7 fac ord flip) i)≠0 := by
    intro i hi0 hi hz0
    have hr := hinge_recurrence F parent left right Lay (refZ7 fac ord flip) ht hz i hi0 hi
    have hsq' : sq (hingeVec Lay i)≠0 := hinge_sq_ne _ (hn i hi)
    apply hsq'
    unfold wf at hz0
    rw [hr,sq_cmul,hz0,Rat.zero_mul]
  let U := dilate (kappaRoot Lay Hgt) Lay (tfield F parent left right Lay (refZ7 fac ord flip) (refEta7 fac ord flip))
  refine ⟨U, ?_⟩
  exact tfield_firstOrder F parent left right Lay (refZ7 fac ord flip) (refEta7 fac ord flip) Hgt
    hp ht hz hw hHg (hinge_sq_ne _ (hn 0 hF)) hR

#print axioms signed_firstOrder_exists
#print axioms root_factor_positive
end ConvexUnfolding.SectionJ.TheoremT
