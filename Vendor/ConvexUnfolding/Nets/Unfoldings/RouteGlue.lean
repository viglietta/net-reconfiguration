module

public import ConvexUnfolding.Nets.Unfoldings.RouteHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Labelled retained-edge gluing from route validity
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter
  ConvexUnfolding.MaskPermutation ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.CT
  ConvexUnfolding.SectionI.Fib.RT

theorem retained_route_label_glue (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (hr : RouteValid m mask (traversal m mask))
    (labOf : RationalArea.Q3 → Nat) (V : Nat → Fin 3 → Point Rat)
    (hG : FieldGlued (trF m mask) (DeterministicTreeChecker.parent (trIn m mask))
      (DeterministicTreeChecker.left (trIn m mask)) (DeterministicTreeChecker.right (trIn m mask)) V)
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
    V i a=V j c ∧ V i b=V j d := by
  obtain ⟨t,ht0,htt,hf,hc0,hc1,hpl,hpr⟩ := retained_route_hinge m mask hm hr labOf e he hb
  obtain ⟨hqa,hqb⟩ := hG t ht0 htt
  have hpt := ((records_valid m mask _ hm hr).2.2 t ht0 htt).1
  have hpf : DeterministicTreeChecker.parent (trIn m mask) t<trF m mask := by
    change DeterministicTreeChecker.parent (records m (traversal m mask)) t<_
    omega
  have hnodes : (i=DeterministicTreeChecker.parent (trIn m mask) t ∧ j=t) ∨
      (i=t ∧ j=DeterministicTreeChecker.parent (trIn m mask) t) := by
    rcases hij with hij|hij <;> rcases hf with hf|hf <;> omega
  rcases hnodes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hae := hd _ hpf a _ (ha.trans (hc0.symm.trans hpl.symm))
    have hbe := hd _ hpf b _ (hb'.trans (hc1.symm.trans hpr.symm))
    have hce := hd _ htt c 0 (hc'.trans hc0.symm)
    have hde := hd _ htt d 1 (hd'.trans hc1.symm)
    subst a; subst b; subst c; subst d
    exact ⟨hqa.symm,hqb.symm⟩
  · have hae := hd _ htt a 0 (ha.trans hc0.symm)
    have hbe := hd _ htt b 1 (hb'.trans hc1.symm)
    have hce := hd _ hpf c _ (hc'.trans (hc0.symm.trans hpl.symm))
    have hde := hd _ hpf d _ (hd'.trans (hc1.symm.trans hpr.symm))
    subst a; subst b; subst c; subst d
    exact ⟨hqa,hqb⟩

#print axioms retained_route_label_glue
end ConvexUnfolding.SectionJ.Development
