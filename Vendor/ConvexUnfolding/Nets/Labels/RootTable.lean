module

public import ConvexUnfolding.Nets.Labels.StarFixed

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The corrected root table and the three source-port edges

The inherited root-table certificate supplies all exterior-face facts. Only
small integer lookup/shape checks are new; the reference face array is not
reevaluated. The three source-port faces are handled symbolically.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionG.SourcePatchLabels
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

theorem tabLook_mem (ss : List ((Nat × Nat) × Nat)) (a b q : Nat)
    (h : ST.tabLook ss a b = some q) : ((a,b),q) ∈ ss := by
  induction ss with
  | nil => simp [ST.tabLook] at h
  | cons e ss ih =>
    obtain ⟨⟨u, v⟩, r⟩ := e
    simp only [ST.tabLook] at h
    split at h
    next he =>
      obtain ⟨rfl, rfl⟩ := he
      have hr : r = q := Option.some.inj h
      subst hr
      exact List.mem_cons_self
    next => exact List.mem_cons_of_mem _ (ih h)

theorem root_tab_shape : ST.rootTab.all (fun e => decide
    ((e.1.1 < 3 ∨ e.1.2 < 3) ∧ e.1.1 < 285 ∧ e.1.2 < 285 ∧
      ¬ (e.1.1 = 2 ∧ e.1.2 = 0) ∧ ¬ (e.1.1 = 1 ∧ e.1.2 = 2) ∧
      ¬ (e.1.1 = 0 ∧ e.1.2 = 1))) = true := by decide

theorem root_lookup_info (a b q : Nat) (ht : ST.tabLook ST.rootTab a b = some q) :
    ((a < 3 ∨ b < 3) ∧ a < 285 ∧ b < 285 ∧
      ¬ (a = 2 ∧ b = 0) ∧ ¬ (a = 1 ∧ b = 2) ∧ ¬ (a = 0 ∧ b = 1)) ∧
    q < 1797 ∧ DF.dirIn (F0 q) a b = true := by
  have hm := tabLook_mem ST.rootTab a b q ht
  have hs := List.all_eq_true.mp root_tab_shape ((a,b),q) hm
  have hg := List.all_eq_true.mp ST.tab_ok ((a,b),q) hm
  simp only [decide_eq_true_eq] at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  exact ⟨hs, hg⟩

theorem root_tab_face (N a b q : Nat) (ht : ST.tabLook ST.rootTab a b = some q) :
    ST.lfR N a b = 2*N+1+q := by
  obtain ⟨⟨hr, ha, hb, h20, h12, h01⟩, _⟩ := root_lookup_info a b q ht
  unfold ST.lfR
  rw [ST.ifn _ _ h20, ST.ifn _ _ h12, ST.ifp _ _ ⟨hr, ha, hb, h01⟩]
  unfold ST.lfX
  rw [ht]

theorem root_tab_pair (N a b q r : Nat)
    (h0 : ST.tabLook ST.rootTab a b = some q)
    (h1 : ST.tabLook ST.rootTab b a = some r) (hne : q ≠ r) :
    StarPair N (ST.lfR N) a b := by
  obtain ⟨⟨_, ha, hb, _⟩, hq, he0⟩ := root_lookup_info a b q h0
  obtain ⟨_, hr, he1⟩ := root_lookup_info b a r h1
  exact starPair_of_exterior N (ST.lfR N) a b q r ha hb hq hr hne
    (root_tab_face N a b q h0) (root_tab_face N b a r h1)
    (dirIn_hasEdge _ _ _ he0)
    (by simpa only [Nat.min_comm, Nat.max_comm] using dirIn_hasEdge _ _ _ he1)

theorem source_root_pair (N a b f q : Nat) (hf : f ≤ 2*N)
    (hsource : ST.lfR N a b = f) (ht : ST.tabLook ST.rootTab b a = some q)
    (he : hasEdge (CanB.FF N f) (min a b, max a b) = true) :
    StarPair N (ST.lfR N) a b := by
  obtain ⟨⟨_, hb, ha, _⟩, hq, hdir⟩ := root_lookup_info b a q ht
  unfold StarPair
  rw [hsource, root_tab_face N b a q ht]
  refine ⟨by unfold Ext.nFaces; omega, by unfold Ext.nFaces; omega, by omega, he, ?_⟩
  apply hasEdge_ext_small N q a b hq ha hb
  simpa only [Nat.min_comm, Nat.max_comm] using dirIn_hasEdge _ _ _ hdir

theorem root_port_01 (N : Nat) : StarPair N (ST.lfR N) 0 1 := by
  apply source_root_pair N 0 1 (2*N) 140 (by omega) (ST.lfR_0_1 N) (by decide)
  rw [CanB.FF_src N (2*N) (by omega)]
  simp [gen, hasEdge, edgeOf]

theorem root_port_20 (N : Nat) (hN : 1 ≤ N) : StarPair N (ST.lfR N) 2 0 := by
  apply source_root_pair N 2 0 0 286 (by omega) (ST.lfR_2_0 N) (by decide)
  rw [CanB.FF_src N 0 (by omega)]
  simp [gen, show ¬ (0 = 2*N) by omega, hasEdge, edgeOf]

theorem root_port_12 (N : Nat) (hN : 1 ≤ N) : StarPair N (ST.lfR N) 1 2 := by
  apply source_root_pair N 1 2 1 281 (by omega) (ST.lfR_1_2 N) (by decide)
  rw [CanB.FF_src N 1 (by omega)]
  simp [gen, show ¬ (1 = 2*N) by omega, hasEdge, edgeOf]

end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.root_tab_pair
#print axioms ConvexUnfolding.SectionJ.Labels.root_port_01
#print axioms ConvexUnfolding.SectionJ.Labels.root_port_20
#print axioms ConvexUnfolding.SectionJ.Labels.root_port_12
