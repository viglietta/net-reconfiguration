import HullVertex

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

variable {x} {d : Solid x.n}

namespace Forms
variable (h : x.Forms d.plane d.offset)
include h

theorem label_vertex {i : Nat} (hi : i < x.verts.length) : d.vertex (x.vtx i) := by
  obtain ⟨f,hf⟩ := x.covered hi
  apply (vertex_test d (h.vertex_inside hi)).mpr
  intro q _ all
  obtain ⟨a,b,c,_,_,_,s,e⟩ := (h.closed f q).mp (all f (h.at_corner hf))
  subst q
  rcases hf with rfl|rfl|rfl
  · have e : x.vtx (x.fa f) = x.bary f 1 0 0 := by
      rw [x.corner_triangle]; simp [fa]
    rw [e] at all ⊢
    have u : d.contains (x.bary f 1 0 0) := e ▸ h.vertex_inside hi
    have zb : b = 0 := (h.readB f).zero (by norm_num) s all u rfl
    have zc : c = 0 := (h.readC f).zero (by norm_num) s all u rfl
    have za : a = 1 := by linarith
    rw [za,zb,zc]
  · have e : x.vtx (x.fb f) = x.bary f 0 1 0 := by
      rw [x.corner_triangle]; simp [fb]
    rw [e] at all ⊢
    have u : d.contains (x.bary f 0 1 0) := e ▸ h.vertex_inside hi
    have za : a = 0 := (h.readA f).zero (by norm_num) s all u rfl
    have zc : c = 0 := (h.readC f).zero (by norm_num) s all u rfl
    have zb : b = 1 := by linarith
    rw [za,zb,zc]
  · have e : x.vtx (x.fc f) = x.bary f 0 0 1 := by
      rw [x.corner_triangle]; simp [fc]
    rw [e] at all ⊢
    have u : d.contains (x.bary f 0 0 1) := e ▸ h.vertex_inside hi
    have za : a = 0 := (h.readA f).zero (by norm_num) s all u rfl
    have zb : b = 0 := (h.readB f).zero (by norm_num) s all u rfl
    have zc : c = 1 := by linarith
    rw [za,zb,zc]

theorem listed (p : V) : p ∈ x.form.vertices.map Target.real ↔ d.vertex p := by
  change p ∈ (x.verts.map point).map Target.real ↔ _
  rw [List.map_map,List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hv
    rw [← eq,List.getElem_eq_getD (h:=hi) ⟨0,0,0⟩]
    exact h.label_vertex hi
  · intro vp
    obtain ⟨i,hi,rfl⟩ := h.has_label vp
    exact ⟨_,pointAt_mem _ _ hi,rfl⟩

theorem common_pair {f g : x.Face} {p q : V} (ne : p ≠ q)
    (hp : common d f g p) (hq : common d f g q) :
    ∃ i j, i < j ∧ x.atCorner f i ∧ x.atCorner g i ∧ x.atCorner f j ∧ x.atCorner g j := by
  obtain ⟨i,u,pr⟩ := h.active_corner hp.1
  have v := (h.vertex_on (x.corner_index u) g).mp (pr g hp.2)
  by_cases t : ∃ j, i ≠ j ∧ x.atCorner f j ∧ x.atCorner g j
  · obtain ⟨j,ij,fu,gv⟩ := t
    rcases lt_or_gt_of_ne ij with w|w
    · exact ⟨i,j,w,u,v,fu,gv⟩
    · exact ⟨j,i,w,fu,gv,u,v⟩
  have same (r : V) (hr : common d f g r) : r = x.vtx i := by
    obtain ⟨a,b,c,pa,pb,pc,s,rfl⟩ := (h.closed _ _).mp hr.1
    have hit := h.active_gap pa pb pc s g hr.2
    have eq (j : Nat) (ke : x.atCorner f j) (l : ℝ)
        (z : l * gap (d.plane g) (d.offset g) (x.vtx j) = 0) :
        l • x.vtx j = l • x.vtx i := by
      by_cases e : l = 0
      · simp [e]
      have m := (mul_eq_zero.mp z).resolve_left e
      have gj := (h.vertex_on (x.corner_index ke) g).mp
        ⟨h.vertex_inside (x.corner_index ke),(sub_eq_zero.mp m).symm⟩
      have ij : i = j := Classical.byContradiction fun diff => t ⟨j,diff,ke,gj⟩
      rw [ij]
    rw [x.corner_triangle,eq _ (x.qa f) a hit.1,eq _ (x.qb f) b hit.2.1,
      eq _ (x.qc f) c hit.2.2,← add_smul,← add_smul,s,one_smul]
  exact (ne ((same p hp).trans (same q hq).symm)).elim

end Forms

end
end NetSpace.Triangle.Input
