module

public import ConvexUnfolding.Nets.Canonical.WRouteCorners
public import ConvexUnfolding.Nets.Canonical.ViewFieldStep

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Labelled positions, fields and hinge sides between two actual view records
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT

noncomputable section

def WCommonEdge (F G : Fin 3 → Nat) (X Y A B : Fin 3 → Point Rat)
    (p q r s : Fin 3) : Prop :=
  p≠q ∧ r≠s ∧ F p=G r ∧ F q=G s ∧ X p=Y r ∧ X q=Y s ∧ A p=B r ∧ A q=B s ∧
    Opposite (X p) (X q) (X (remaining p q)) (Y (remaining r s))

theorem w_record_hinge_field (I : DeterministicTreeChecker.Input) (hI : DeterministicTreeChecker.InputValid I)
    (P : Nat → Fin 3 → Point Rat) (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (H : Nat → Fin 3 → Rat) (lab : Nat → Fin 3 → Nat) (r s : Nat)
    (h : wTraversalHinge I r s) (hg : SectionJ.Fib.RefTreeGeometry I P L)
    (hf : FirstOrderField I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
      (DeterministicTreeChecker.right I) L H U)
    (hl : ∀ i, 0<i → i<I.length →
      lab i 0=lab (DeterministicTreeChecker.parent I i) (DeterministicTreeChecker.left I i) ∧
      lab i 1=lab (DeterministicTreeChecker.parent I i) (DeterministicTreeChecker.right I i)) :
    ∃ a b c d, WCommonEdge (lab r) (lab s) (corner (L r)) (corner (L s)) (U r) (U s) a b c d := by
  obtain ⟨i,hi,hb,e⟩ := h
  let p := DeterministicTreeChecker.parent I i
  let l := DeterministicTreeChecker.left I i
  let k := DeterministicTreeChecker.right I i
  have hne : l≠k := (hI.2.2 i hi hb).2.1
  obtain ⟨_,hA,hB⟩ := hg.1 i hi hb
  obtain ⟨uA,uB⟩ := hf.1 i hi hb
  obtain ⟨la,lb⟩ := hl i hi hb
  have ho := hg.2.2 i hi hb
  rcases e with ⟨er,es⟩|⟨er,es⟩ <;> rw [er,es]
  · refine ⟨l,k,0,1,hne,by decide,la.symm,lb.symm,hA.symm,hB.symm,uA.symm,uB.symm,?_⟩
    change Opposite (corner (L p) l) (corner (L p) k) (corner (L p) (remaining l k)) (L i).c
    rw [← hA,← hB]
    exact ho
  · refine ⟨0,1,l,k,by decide,hne,la,lb,hA,hB,uA,uB,?_⟩
    exact opposite_symm _ _ _ _ ho

theorem w_canonical_hinge_field (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (part : List Nat) (hp : part∈parts x)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (r s : Nat)
    (h : wTraversalHinge (canonicalInput x part) r s)
    (hg : SectionJ.Fib.RefTreeGeometry (canonicalInput x part)
      (viewPoint x (canonicalA x part) (canonicalG x) o) L)
    (hf : FirstOrderField (canonicalInput x part).length (DeterministicTreeChecker.parent (canonicalInput x part))
      (DeterministicTreeChecker.left (canonicalInput x part)) (DeterministicTreeChecker.right (canonicalInput x part))
      L (viewHeight x (canonicalA x part) (canonicalG x) o) U) :
    let lab := viewLabel x (canonicalA x part) (canonicalG x)
    ∃ a b c d, WCommonEdge (lab r) (lab s) (corner (L r)) (corner (L s)) (U r) (U s) a b c d := by
  intro lab
  have hv := canonical_view_valid x src hx part hp
  exact w_record_hinge_field _ (canonical_input_valid x src hx part hp) _ L U _ lab r s h hg hf
    (view_labels_glued x src hx _ _ (canonical_A_inside x src hx part hp) hv.1 hv.2)

private theorem w_remaining_rev (a b : Fin 3) : remaining a b=remaining b a := by
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl <;> rfl

private theorem w_opposite_rev (a b c d : Point Rat) (h : Opposite a b c d) : Opposite b a c d := by
  unfold Opposite orient at *
  grind

/-- The two common labels select the W edge in its prescribed orientation, including a reversal. -/
theorem w_named_common_edge (F G : Fin 3 → Nat) (X Y A B : Fin 3 → Point Rat)
    (p q r s : Fin 3) (h : ∃ i j k l, WCommonEdge F G X Y A B i j k l)
    (ht : ∀ i j, F i=G j ↔ (i=p ∧ j=r) ∨ (i=q ∧ j=s)) :
    WCommonEdge F G X Y A B p q r s := by
  obtain ⟨i,j,k,l,hn,hm,h0,h1,hx,hy,ha,hb,ho⟩ := h
  rcases (ht i k).mp h0 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (ht j l).mp h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact False.elim (hn rfl)
  · exact ⟨hn,hm,h0,h1,hx,hy,ha,hb,ho⟩
  · exact ⟨Ne.symm hn,Ne.symm hm,h1,h0,hy,hx,hb,ha,by
      simpa only [w_remaining_rev j i,w_remaining_rev l k] using w_opposite_rev _ _ _ _ ho⟩
  · exact False.elim (hn rfl)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_record_hinge_field
#print axioms ConvexUnfolding.SectionJ.Canonical.w_named_common_edge
