module

public import ConvexUnfolding.Nets.Tables.FieldDomainActual

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The actual selected-hinge domain graph

the exact exterior incidence certificate.

Reflection changes hinge vertex labels but preserves its two face indices.
Sorting also preserves graph adjacency. Consequently the graph used by actual
propagation is exactly the certified exterior selected-edge graph.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.DecodePython (isPortIdx_one sel_in allV_lt)
open ConvexUnfolding.ConnectedDevelopment (Reach)

theorem domainAdj_iff (sel : List (Nat × Nat × (Nat × Nat))) (f g : Nat) :
    g∈domainAdj sel f ↔ Adj (sel.map (fun h => (h.1,h.2.1))) f g := by
  constructor
  · intro hg
    obtain ⟨gab,hgab,he⟩ := List.mem_map.mp hg
    obtain ⟨h,hh,hs⟩ := List.mem_filterMap.mp hgab
    split at hs
    next hf =>
      have heq := Option.some.inj hs
      cases heq
      have hg' : h.2.1=g := he
      exact Or.inl (List.mem_map.mpr ⟨h,hh,by rw [hf,hg']⟩)
    next hf =>
      split at hs
      next hf' =>
        have heq := Option.some.inj hs
        cases heq
        have hg' : h.1=g := he
        exact Or.inr (List.mem_map.mpr ⟨h,hh,by rw [hg',hf']⟩)
      next => contradiction
  · intro hg
    rcases hg with hg|hg
    · obtain ⟨h,hh,he⟩ := List.mem_map.mp hg
      have h1 : h.1=f := congrArg Prod.fst he
      have h2 : h.2.1=g := congrArg Prod.snd he
      refine List.mem_map.mpr ⟨(h.2.1,h.2.2.1,h.2.2.2),?_,h2⟩
      exact List.mem_filterMap.mpr ⟨h,hh,by simp [h1]⟩
    · obtain ⟨h,hh,he⟩ := List.mem_map.mp hg
      have h1 : h.1=g := congrArg Prod.fst he
      have h2 : h.2.1=f := congrArg Prod.snd he
      by_cases heq : f=g
      · subst heq
        refine List.mem_map.mpr ⟨(h.2.1,h.2.2.1,h.2.2.2),?_,h2⟩
        exact List.mem_filterMap.mpr ⟨h,hh,by simp [h1]⟩
      · refine List.mem_map.mpr ⟨(h.1,h.2.2.1,h.2.2.2),?_,h1⟩
        exact List.mem_filterMap.mpr ⟨h,hh,by simp [h1,h2,Ne.symm heq]⟩

theorem selected_pairs_mem (N : Nat) (e : List Bool) (L : LayoutState) (p : Nat × Nat) :
    p∈(selectedHinges N e L).map (fun h => (h.1,h.2.1)) ↔ p∈selEdges 1 e allV := by
  constructor
  · intro hp
    obtain ⟨h,hh,he⟩ := List.mem_map.mp hp
    unfold selectedHinges at hh
    rw [List.mem_mergeSort] at hh
    obtain ⟨i,hi,heh⟩ := List.mem_map.mp hh
    obtain ⟨hir,hbit⟩ := List.mem_filter.mp hi
    have hil := List.mem_range.mp hir
    have hbit' : bit e i=true ∧ isPortB (E0 i)=false := by
      simpa only [Bool.and_eq_true,Bool.not_eq_true'] using hbit
    have hep : p=I0 i := by
      rw [← he,← heh]
      by_cases hc : 561≤(I0 i).1 ∧ 561≤(I0 i).2 <;> simp only [hc,and_self,ite_true,ite_false]
    rw [hep]
    obtain ⟨h1,_,hrest⟩ := inc_spec i hil
    have h2 : (I0 i).2<1797 := by
      rcases hrest with ⟨hp,_⟩|⟨_,_,h2,_⟩
      · exact False.elim (Bool.noConfusion (hbit'.2.symm.trans hp))
      · exact h2
    exact sel_of 1 e allV i hil hbit'.1 hbit'.2
      (by rw [isPortIdx_one i hil]; exact hbit'.2) (by simp [allV,h1]) (by simp [allV,h2])
  · intro hp
    obtain ⟨i,hi,hbit,hnp,_,he,_,_⟩ := sel_nonport 1 e allV p hp
    rw [he]
    unfold selectedHinges
    refine List.mem_map.mpr ⟨_,List.mem_mergeSort.mpr (List.mem_map.mpr ⟨i,?_,rfl⟩),?_⟩
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simp [hbit,hnp]⟩
    · by_cases hc : 561≤(I0 i).1 ∧ 561≤(I0 i).2 <;> simp only [hc,and_self,ite_true,ite_false]

theorem selected_domain_iff (N : Nat) (e : List Bool) (L : LayoutState) (f g : Nat) :
    g∈domainAdj (selectedHinges N e L) f ↔ Adj (selEdges 1 e allV) f g := by
  rw [domainAdj_iff]
  exact or_congr (selected_pairs_mem N e L (f,g)) (selected_pairs_mem N e L (g,f))

theorem selected_domain_bound (N : Nat) (e : List Bool) (L : LayoutState) :
    ∀ f g, g∈domainAdj (selectedHinges N e L) f → g<1797 := by
  intro f g hg
  have hh := (selected_domain_iff N e L f g).mp hg
  rcases hh with hh|hh
  · exact (sel_in e allV allV_lt (f,g) hh).2.1
  · exact (sel_in e allV allV_lt (g,f) hh).1

theorem selected_domain_reach (N : Nat) (e : List Bool) (L : LayoutState) (root q : Nat)
    (h : Reach (Adj (selEdges 1 e allV)) root q) :
    Reach (fun f g => g∈domainAdj (selectedHinges N e L) f) root q := by
  induction h with
  | refl => exact .refl
  | step hp he ih => exact .step ih ((selected_domain_iff N e L _ _).mpr he)

theorem selected_propagate_complete (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (L : LayoutState) (root : Nat) (hr : root<1797) (q : Nat)
    (hq : Reach (Adj (selEdges 1 e allV)) root q) :
    ((propagate P H N L (selectedHinges N e L) root).getD q none).isSome=true :=
  propagate_complete P H N L _ root (selected_domain_bound N e L) hr q
    (selected_domain_reach N e L root q hq)

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.selected_propagate_complete
