module

public import ConvexUnfolding.Nets.Unfoldings.RetainedGeometry
public import ConvexUnfolding.Nets.Labels.RecordHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Opposite sides in the labels of an actual retained edge

This adapter includes either traversal
direction, and arbitrary corner permutations of the two incident faces.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.MaskPermutation
  ConvexUnfolding.MaskAdapter ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.CT

theorem three_labels_injective (L : Fin 3 → Nat)
    (hd : L 0≠L 1 ∧ L 1≠L 2 ∧ L 0≠L 2) (a b : Fin 3) (h : L a=L b) : a=b := by
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl <;>
    first | rfl | exact False.elim (hd.1 h) | exact False.elim (hd.1 h.symm) |
      exact False.elim (hd.2.1 h) | exact False.elim (hd.2.1 h.symm) |
      exact False.elim (hd.2.2 h) | exact False.elim (hd.2.2 h.symm)

theorem retained_label_opposite (m : Mesh) (mask : List Bool) (hc : check m mask=true)
    (labOf : RationalArea.Q3 → Nat) (q : Nat → Triangle Rat)
    (ht : TreeGlued (trF m mask) (DeterministicTreeChecker.parent (trIn m mask))
      (DeterministicTreeChecker.left (trIn m mask)) (DeterministicTreeChecker.right (trIn m mask)) q)
    (ho : HingeOpposite (trF m mask) (DeterministicTreeChecker.parent (trIn m mask))
      (DeterministicTreeChecker.left (trIn m mask)) (DeterministicTreeChecker.right (trIn m mask)) q)
    (hd : ∀ i, i<trF m mask → ∀ a b, RT.labT labOf m mask i a=RT.labT labOf m mask i b → a=b)
    (e : Nat) (he : e<m.edges.length) (hb : mask.getD e false=true)
    (i j : Nat)
    (hij : (sourceToOrder (traversal m mask) (edgeAt m e).face0=i ∧
        sourceToOrder (traversal m mask) (edgeAt m e).face1=j) ∨
      (sourceToOrder (traversal m mask) (edgeAt m e).face0=j ∧
        sourceToOrder (traversal m mask) (edgeAt m e).face1=i))
    (a b c d : Fin 3)
    (ha : RT.labT labOf m mask i a=(RT.edgeEnds labOf m e).1)
    (hb' : RT.labT labOf m mask i b=(RT.edgeEnds labOf m e).2)
    (hc' : RT.labT labOf m mask j c=(RT.edgeEnds labOf m e).1)
    (hd' : RT.labT labOf m mask j d=(RT.edgeEnds labOf m e).2) :
    Opposite (corner (q i) a) (corner (q i) b)
      (corner (q i) (remaining a b)) (corner (q j) (remaining c d)) := by
  obtain ⟨t,ht0,htt,hf,hc0,hc1,hpl,hpr⟩ := RT.retained_is_hinge m mask hc labOf e he hb
  obtain ⟨hpt,hqa,hqb⟩ := ht t ht0 htt
  have hpf : DeterministicTreeChecker.parent (trIn m mask) t<trF m mask := by omega
  have hop := ho t ht0 htt
  have hnodes : (i=DeterministicTreeChecker.parent (trIn m mask) t ∧ j=t) ∨
      (i=t ∧ j=DeterministicTreeChecker.parent (trIn m mask) t) := by
    rcases hij with hij|hij <;> rcases hf with hf|hf <;> omega
  rcases hnodes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hae := hd _ hpf a _ (ha.trans (hc0.symm.trans hpl.symm))
    have hbe := hd _ hpf b _ (hb'.trans (hc1.symm.trans hpr.symm))
    have hce := hd _ htt c 0 (hc'.trans hc0.symm)
    have hde := hd _ htt d 1 (hd'.trans hc1.symm)
    subst a; subst b; subst c; subst d
    simpa [hqa,hqb,show remaining 0 1=2 from rfl,corner] using hop
  · have hae := hd _ htt a 0 (ha.trans hc0.symm)
    have hbe := hd _ htt b 1 (hb'.trans hc1.symm)
    have hce := hd _ hpf c _ (hc'.trans (hc0.symm.trans hpl.symm))
    have hde := hd _ hpf d _ (hd'.trans (hc1.symm.trans hpr.symm))
    subst a; subst b; subst c; subst d
    simpa [show remaining 0 1=2 from rfl,corner] using opposite_symm _ _ _ _ hop

#print axioms retained_label_opposite
end ConvexUnfolding.SectionJ.Development
