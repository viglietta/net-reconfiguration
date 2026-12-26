module

public import ConvexUnfolding.Nets.Labels.Endpoints

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# From two incident reference faces to the exact tree-label contract

The target mesh constructor already checks that each sorted edge label has
exactly two incident facets. Two distinct reference faces containing the same
edge therefore identify those two mesh facets. Transporting their indices by
the checker's `sourceToOrder` yields `Fib.RT.LabelId`.

The generic adapter retains only the explicit reference-star incidence
statement `StarPair`; later modules prove it for the corrected `ST.lfR`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

/-- Two distinct bounded full faces contain the endpoints of a directed star edge. -/
def StarPair (N : Nat) (lf : Nat → Nat → Nat) (z w : Nat) : Prop :=
  lf z w < Ext.nFaces N ∧ lf w z < Ext.nFaces N ∧ lf z w ≠ lf w z ∧
  hasEdge (CanB.FF N (lf z w)) (min z w, max z w) = true ∧
  hasEdge (CanB.FF N (lf w z)) (min z w, max z w) = true

theorem StarPair.symm {N : Nat} {lf : Nat → Nat → Nat} {z w : Nat}
    (h : StarPair N lf z w) : StarPair N lf w z := by
  obtain ⟨h0, h1, hn, he0, he1⟩ := h
  exact ⟨h1, h0, Ne.symm hn, by simpa only [Nat.min_comm, Nat.max_comm] using he1,
    by simpa only [Nat.min_comm, Nat.max_comm] using he0⟩

theorem StarPair.distinct {N : Nat} {lf : Nat → Nat → Nat} {z w : Nat}
    (h : StarPair N lf z w) : z ≠ w := by
  intro he
  subst he
  exact h.2.2.1 rfl

/-- Two distinct facets containing an increasing label are exactly its stored edge faces. -/
theorem edge_of_two_faces (d : Data) (m : Mesh) (hm : meshFromData d = some m)
    (e : Nat × Nat) (he : e.1 < e.2) (u v : Nat)
    (hu : u < m.faces.length) (hv : v < m.faces.length) (hne : u ≠ v)
    (huc : containsVertex ((faceLabels d).getD u ⟨0,0,0⟩) e.1 = true ∧
      containsVertex ((faceLabels d).getD u ⟨0,0,0⟩) e.2 = true)
    (hvc : containsVertex ((faceLabels d).getD v ⟨0,0,0⟩) e.1 = true ∧
      containsVertex ((faceLabels d).getD v ⟨0,0,0⟩) e.2 = true) :
    ∃ p, p < m.edges.length ∧ (edgeLabels (faceLabels d)).getD p (0,0) = e ∧
      (((edgeAt m p).face0 = u ∧ (edgeAt m p).face1 = v) ∨
       ((edgeAt m p).face0 = v ∧ (edgeAt m p).face1 = u)) := by
  obtain ⟨_, hfaces, _, _⟩ := HullEdgeIncidence.meshFromData_decomposition d m hm
  have hlen : m.faces.length = (faceLabels d).length := by
    rw [hfaces]
    simp only [faceLabels, List.length_map]
  have hum : (faceLabels d).getD u ⟨0,0,0⟩ ∈ faceLabels d :=
    CanB.getD_mem_of_lt _ _ _ (by omega)
  have hstrict := PropW.BodyView.facets_strict d m hm _ hum
  have hmem : e ∈ edgeLabels (faceLabels d) := by
    rw [TriangleEdges.mem_edgeLabels_iff]
    exact ⟨_, hum, (CanB.facet_pair_iff _ hstrict.1 hstrict.2 e).mpr ⟨he, huc⟩⟩
  obtain ⟨p, hp, hl⟩ := PropW.BodyView.edge_of_label d m hm e hmem
  have hi := PropW.BodyView.edge_incident d m hm p hp
  rw [hl] at hi
  have hi' : incident (faceLabels d) e = [(edgeAt m p).face0, (edgeAt m p).face1] := by
    simpa only [edgeAt, PropW.ViewValid.getD_eq_getElem' _ _ _ hp] using hi
  have hui : u ∈ incident (faceLabels d) e :=
    (HullEdgeIncidence.mem_incident_iff _ _ _).mpr ⟨by omega, huc⟩
  have hvi : v ∈ incident (faceLabels d) e :=
    (HullEdgeIncidence.mem_incident_iff _ _ _).mpr ⟨by omega, hvc⟩
  rw [hi'] at hui hvi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hui hvi
  exact ⟨p, hp, hl, by omega⟩

/-- The actual body satisfies `LabelId` whenever its reference star pairs are identified. -/
theorem labelId_of_star_pairs (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W)
    (lf : Nat → Nat → Nat) (S : List Nat) (nb : Nat → List Nat)
    (hpairs : ∀ z ∈ S, ∀ w ∈ nb z, StarPair (srcN x) lf z w) :
    Fib.RT.LabelId (srcN x) (mesh x) mask (labelOfData (data x))
      (fun z w => sourceToOrder (traversal (mesh x) mask) (Ext.actIdx (srcN x) (lf z w))) S nb := by
  have hm := mesh_from_data x src hx
  obtain ⟨hlen, hinj, _, hget⟩ :=
    PropW.BodyView.body_faces Ext.coeffHeight x src hx (mesh x) hm
  intro z hz w hw
  have hpair := hpairs z hz w hw
  have hzw := hpair.distinct
  obtain ⟨h0, h1, hne, he0, he1⟩ := hpair
  have hlt : min z w < max z w := by
    by_cases h : z ≤ w
    · rw [Nat.min_eq_left h, Nat.max_eq_right h]
      omega
    · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]
      omega
  have cont : ∀ f, f < Ext.nFaces (srcN x) →
      hasEdge (CanB.FF (srcN x) f) (min z w, max z w) = true →
      containsVertex ((faceLabels (data x)).getD (Ext.actIdx (srcN x) f) ⟨0,0,0⟩) (min z w) = true ∧
      containsVertex ((faceLabels (data x)).getD (Ext.actIdx (srcN x) f) ⟨0,0,0⟩) (max z w) = true := by
    intro f hf he
    rw [hget f hf, PropW.BodyView.contains_toFL, PropW.BodyView.contains_toFL]
    exact (CanB.hasEdge_iff_corners _ _ hlt).mp he
  obtain ⟨p, hp, hl, hfaces⟩ := edge_of_two_faces (data x) (mesh x) hm
    (min z w, max z w) hlt (Ext.actIdx (srcN x) (lf z w)) (Ext.actIdx (srcN x) (lf w z))
    (by rw [hlen]; exact PropW.BodyView.actIdx_lt _ _ h0)
    (by rw [hlen]; exact PropW.BodyView.actIdx_lt _ _ h1)
    (fun he => hne (hinj _ _ h0 h1 he)) (cont _ h0 he0) (cont _ h1 he1)
  have hpl : p < (fullLabels (srcN x)).length := by
    rw [← edge_labels x src hx, ← PropW.BodyView.edges_length (data x) (mesh x) hm]
    exact hp
  have hlabel : (fullLabels (srcN x)).getD p (0,0) = (min z w, max z w) := by
    rw [← edge_labels x src hx]
    exact hl
  refine ⟨p, hpl, hlabel, hp, ?_, ?_⟩
  · rcases hfaces with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨congrArg _ ha, congrArg _ hb⟩
    · exact Or.inr ⟨congrArg _ ha, congrArg _ hb⟩
  · rw [edge_ends_label (data x) (mesh x) hm p hp, hl]
    by_cases h : z ≤ w
    · exact Or.inl (by rw [Nat.min_eq_left h, Nat.max_eq_right h])
    · exact Or.inr (by rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)])

end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.edge_of_two_faces
#print axioms ConvexUnfolding.SectionJ.Labels.labelId_of_star_pairs
