module

public import ConvexUnfolding.Nets.TheoremT.X1Propagation

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Binding the literal first-component selector to a geometric field

The concrete selector in `Ext.nvWith` is retained. Root phases and retained
hinge gluing determine its value whenever one component reaches the face.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def bridgeFace (i : Nat) : Nat := (I0 (portIdx i)).1

theorem bridge_getD (i : Nat) (hi : i<3) :
    ([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0=bridgeFace i :=
  three_map_getD _ _ i hi

theorem components_getD (prop : Nat → List (Option (Rat × Q2))) (i : Nat) (hi : i<3) :
    ([0,1,2].map (fun j => prop (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD j 0))).getD i []=
      prop (bridgeFace i) := by
  rw [three_map_getD _ _ i hi,bridge_getD i hi]

theorem nvWith_eq_of_fields (lp : Nat → Q2) (prop : Nat → List (Option (Rat × Q2)))
    (ph : List (Rat × Q2)) (cs : Nat → Q2 → Q2) (fa : Nat → Rat × Q2 → Q2 → Q2)
    (L : LayoutState) (q k : Nat) (A : Rat × Q2)
    (hfields : ∀ i, i<3 → ∀ ff, (prop (bridgeFace i)).getD q none=some ff →
      A=shifted ff ((ph.getD i (0,(0,0))).1,
        sub2 (ph.getD i (0,(0,0))).2 (cs (bridgeFace i) (lp i))))
    (hcov : ∃ i, i<3 ∧ ((prop (bridgeFace i)).getD q none).isSome=true) :
    nvWith lp prop ph cs fa L q k=fa q A (lp ((triList (lface L q)).getD k 0)) := by
  unfold nvWith
  dsimp only
  generalize hf : [0,1,2].find? _=r
  cases r with
  | none =>
    obtain ⟨i,hi,hs⟩ := hcov
    have hm : i∈[0,1,2] := by simp; omega
    have hn := (List.find?_eq_none.mp hf) i hm
    rw [components_getD prop i hi] at hn
    exact False.elim (hn hs)
  | some i =>
    have hi : i<3 := by
      have hm := List.mem_of_find?_eq_some hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      omega
    have hs := List.find?_some (p := fun j =>
      ((([0,1,2].map (fun l => prop (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD l 0))).getD j []).getD q none).isSome)
      (a := i) hf
    rw [components_getD prop i hi] at hs
    obtain ⟨ff,hff⟩ := Option.isSome_iff_exists.mp hs
    simp only [Option.map_some,Option.getD_some,components_getD prop i hi,bridge_getD i hi,hff,Option.getD_some]
    rw [hfields i hi ff hff]
    rfl

theorem sourceValue_eq_field (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (s0 s : Rat) (m0 m : Q2)
    (A : Nat → Rat × Q2)
    (hroots : ∀ i, i<3 →
      let phi := (sourcePhases (lP P N (layoutOf P N e)) s0 s m0.1 m0.2 m.1 m.2).getD i (0,(0,0))
      A (bridgeFace i)=(phi.1,sub2 phi.2
        (capS P H N (layoutOf P N e) (bridgeFace i) (lP P N (layoutOf P N e) i))))
    (hglue : ∀ h, h∈selectedHinges N e (layoutOf P N e) →
      fieldAt P H N (layoutOf P N e) h.2.1 (A h.2.1) (lP P N (layoutOf P N e) h.2.2.1)=
        fieldAt P H N (layoutOf P N e) h.1 (A h.1) (lP P N (layoutOf P N e) h.2.2.1) ∧
      fieldAt P H N (layoutOf P N e) h.2.1 (A h.2.1) (lP P N (layoutOf P N e) h.2.2.2)=
        fieldAt P H N (layoutOf P N e) h.1 (A h.1) (lP P N (layoutOf P N e) h.2.2.2))
    (q k : Nat)
    (hcov : ∃ i, i<3 ∧
      ((propagate P H N (layoutOf P N e) (selectedHinges N e (layoutOf P N e)) (bridgeFace i)).getD q none).isSome=true) :
    sourceValue P H N e s0 s m0 m q k=
      fieldAt P H N (layoutOf P N e) q (A q)
        (lP P N (layoutOf P N e) ((triList (lface (layoutOf P N e) q)).getD k 0)) := by
  unfold sourceValue
  apply nvWith_eq_of_fields _ _ _ _ _ _ _ _ (A q) ?_ hcov
  intro i hi ff hff
  apply x1_coefficients_unique P H N e hP hd (bridgeFace i) ?_ A _ (hroots i hi) hglue q ff hff
  have hr := port_root_lt i
  rw [bridge_getD i hi] at hr
  exact hr

#print axioms nvWith_eq_of_fields
#print axioms sourceValue_eq_field
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
