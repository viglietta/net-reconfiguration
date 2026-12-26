module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootBoundary
public import ConvexUnfolding.Nets.Labels.Layout
public import ConvexUnfolding.Nets.PropW.BodyView
public import ConvexUnfolding.Nets.Canonical.ConBody
public import ConvexUnfolding.Input.HullEdgeIncidence
public import ConvexUnfolding.Input.TriangleEdges
public import ConvexUnfolding.Nets.Fibers.MaskDecodeFacts

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Cut reachability across the edges of the actual body

A coloring that is constant on the cut edges is constant on all mesh edges.
Indeed each bicolored triangle supplies two different bicolored sides.
If these sides were retained, they would give a nonempty subgraph of the
retained dual tree with no leaf. Apply this result to the color given by
membership in one connected component of the literal cut-edge graph.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.BinaryTarget ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW.BodyView
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionI.Fib.MC ConvexUnfolding.SectionI.Fib.L43

private theorem different_crossing_side (B : Nat → Bool) (F : FacetLabel)
    (hab : F.a < F.b) (hbc : F.b < F.c) (e : Nat × Nat)
    (hside : e = (F.a,F.b) ∨ e = (F.a,F.c) ∨ e = (F.b,F.c)) (hm : B e.1 ≠ B e.2) :
    ∃ e', (e' = (F.a,F.b) ∨ e' = (F.a,F.c) ∨ e' = (F.b,F.c)) ∧
      e' ≠ e ∧ B e'.1 ≠ B e'.2 := by
  rcases hside with rfl | rfl | rfl
  · by_cases h : B F.a = B F.c
    · exact ⟨(F.b,F.c), Or.inr (Or.inr rfl), by simp only [ne_eq, Prod.mk.injEq]; omega,
        fun he => hm (h.trans he.symm)⟩
    · exact ⟨(F.a,F.c), Or.inr (Or.inl rfl), by simp only [ne_eq, Prod.mk.injEq]; omega, h⟩
  · by_cases h : B F.a = B F.b
    · exact ⟨(F.b,F.c), Or.inr (Or.inr rfl), by simp only [ne_eq, Prod.mk.injEq]; omega,
        fun he => hm (h.trans he)⟩
    · exact ⟨(F.a,F.b), Or.inl rfl, by simp only [ne_eq, Prod.mk.injEq]; omega, h⟩
  · by_cases h : B F.a = B F.b
    · exact ⟨(F.a,F.c), Or.inr (Or.inl rfl), by simp only [ne_eq, Prod.mk.injEq]; omega,
        fun he => hm (h.symm.trans he)⟩
    · exact ⟨(F.a,F.b), Or.inl rfl, by simp only [ne_eq, Prod.mk.injEq]; omega, h⟩

/-- A component coloring of cut vertex labels is constant across retained
edges as well. All incidence premises follow from mesh parsing. -/
theorem cut_colors_equal (d : Data) (m : Mesh) (hm : meshFromData d = some m)
    (mask : List Bool) (r : List Visit) (hr : RouteValid m mask r) (B : Nat → Bool)
    (hcut : ∀ k, k < m.edges.length → mask.getD k false = false →
      B ((edgeLabels (faceLabels d)).getD k (0,0)).1 =
        B ((edgeLabels (faceLabels d)).getD k (0,0)).2) :
    ∀ e ∈ edgeLabels (faceLabels d), B e.1 = B e.2 := by
  let L := fun k => (edgeLabels (faceLabels d)).getD k (0,0)
  let P := fun k => B (L k).1 ≠ B (L k).2
  have kept : ∀ k, k < m.edges.length → P k → mask.getD k false = true := by
    intro k hk h
    cases hb : mask.getD k false
    · exact (h (hcut k hk hb)).elim
    · rfl
  have inc : ∀ k, k < m.edges.length → ∀ f,
      f ∈ incident (faceLabels d) (L k) ↔
      f = (edgeAt m k).face0 ∨ f = (edgeAt m k).face1 := by
    intro k hk f
    change f ∈ incident (faceLabels d) ((edgeLabels (faceLabels d)).getD k (0,0)) ↔ _
    rw [edge_incident d m hm k hk]
    simp [edgeAt, List.getElem?_eq_getElem hk]
  have allclear := no_retained_marked_boundary m mask r hr P kept (by
    intro k hk hP f hf
    have hfc := (HullEdgeIncidence.mem_incident_iff _ _ _).mp ((inc k hk f).mpr hf)
    let F := (faceLabels d).getD f ⟨0,0,0⟩
    have hFm : F ∈ faceLabels d := CanB.getD_mem_of_lt _ _ _ hfc.1
    obtain ⟨hab, hbc⟩ := facets_strict d m hm F hFm
    have hkm : L k ∈ edgeLabels (faceLabels d) :=
      CanB.getD_mem_of_lt _ _ _ (by rwa [← edges_length d m hm])
    obtain ⟨hhull, _, _, _⟩ := HullEdgeIncidence.meshFromData_decomposition d m hm
    have hlt := (HullEdgeIncidence.edgeLabels_bounds _ _ hhull _ hkm).1
    have hside := (CanB.facet_pair_iff F hab hbc (L k)).mpr ⟨hlt, hfc.2⟩
    obtain ⟨s, hs, hsk, hmix⟩ := different_crossing_side B F hab hbc (L k) hside hP
    have hsm : s ∈ edgeLabels (faceLabels d) :=
      (TriangleEdges.mem_edgeLabels_iff _ _).mpr ⟨F, hFm, hs⟩
    obtain ⟨t, ht, hts⟩ := edge_of_label d m hm _ hsm
    change L t = s at hts
    refine ⟨t, ht, ?_, ?_, (inc t ht f).mp ?_⟩
    · change B (L t).1 ≠ B (L t).2
      rwa [hts]
    · intro h; subst t; exact hsk hts.symm
    · rw [hts]
      exact (HullEdgeIncidence.mem_incident_iff _ _ _).mpr
        ⟨hfc.1, ((CanB.facet_pair_iff F hab hbc s).mp hs).2⟩)
  intro e he
  obtain ⟨k, hk, hke⟩ := edge_of_label d m hm _ he
  change L k = e at hke
  have h := allclear k hk
  change ¬ (B (L k).1 ≠ B (L k).2) at h
  rw [hke] at h
  exact Classical.not_not.mp h

/-- Both ends of each edge are joined by cut edges of any accepted mask. -/
theorem cut_reach_edge_ends (x : W) (src : BinarySource.Source)
    (hp : BinarySource.parse x = some src) (mask : W) (hck : check (Labels.mesh x) mask = true)
    (e : Nat × Nat) (he : e ∈ fullLabels (srcN x)) :
    Reach (Kmask (srcN x) mask) e.1 e.2 := by
  classical
  let K := Kmask (srcN x) mask
  let B := fun v => decide (Reach K e.1 v)
  have hcols := cut_colors_equal (Labels.data x) (Labels.mesh x)
    (Labels.mesh_from_data x src hp) mask (traversal (Labels.mesh x) mask)
    (H1Cert.Acyc.routeValid_of_check hck) B (by
      intro k hk hb
      let L := fullLabels (srcN x)
      rw [Labels.edge_labels x src hp]
      have hk' : k < L.length := by
        unfold L
        rw [← Labels.edge_labels x src hp, ← edges_length _ _ (Labels.mesh_from_data x src hp)]
        exact hk
      let t := L.getD k (0,0)
      have hm : t ∈ fullLabels (srcN x) := CanB.getD_mem_of_lt L _ _ hk'
      rw [← Labels.edge_labels x src hp] at hm
      obtain ⟨hhull, _, _, _⟩ := HullEdgeIncidence.meshFromData_decomposition _ _ (Labels.mesh_from_data x src hp)
      have hlt := (HullEdgeIncidence.edgeLabels_bounds _ _ hhull t hm).1
      have hK : K t.1 t.2 := ⟨k, hk', by
        rw [Nat.min_eq_left (Nat.le_of_lt hlt), Nat.max_eq_right (Nat.le_of_lt hlt)], hb⟩
      have hiff : Reach K e.1 t.1 ↔ Reach K e.1 t.2 :=
        ⟨fun h => Reach.step h hK, fun h => Reach.step h (Kmask_symm _ _ _ _ hK)⟩
      exact congrArg (fun P : Prop => decide P) (propext hiff))
  rw [Labels.edge_labels x src hp] at hcols
  have h := hcols e he
  change decide (Reach K e.1 e.1) = decide (Reach K e.1 e.2) at h
  have ht : decide (Reach K e.1 e.1) = true := decide_eq_true Reach.refl
  exact of_decide_eq_true (h ▸ ht)

/-- The literal edges (0,3), (1,5), (2,6) lead to stops via the cut graph. -/
theorem cut_root_reaches_stop (x : W) (src : BinarySource.Source)
    (hp : BinarySource.parse x = some src) (mask : W) (hck : check (Labels.mesh x) mask = true)
    (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    ∃ r, stopB r = true ∧ Reach (Kmask (srcN x) mask) c r := by
  have literal : ∀ u v, u < 285 → v < 285 → (u,v) ∈ extEdgesLit →
      (u,v) ∈ fullLabels (srcN x) := by
    intro u v hu hv h
    apply (fullLabels_perm _).mem_iff.mpr
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(u,v), h, by
      simp only [shiftPair, Fib.MD.sh_small _ _ hu, Fib.MD.sh_small _ _ hv]⟩
  rcases hc with rfl | rfl | rfl
  · exact ⟨3, by decide, cut_reach_edge_ends x src hp mask hck (0,3)
      (literal 0 3 (by decide) (by decide) (by decide +kernel))⟩
  · exact ⟨5, by decide, cut_reach_edge_ends x src hp mask hck (1,5)
      (literal 1 5 (by decide) (by decide) (by decide +kernel))⟩
  · exact ⟨6, by decide, cut_reach_edge_ends x src hp mask hck (2,6)
      (literal 2 6 (by decide) (by decide) (by decide +kernel))⟩

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.cut_root_reaches_stop
