import HullCorners

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

theorem label_injective : Function.Injective x.label := by
  intro i j h
  have size (k : Fin x.mesh.edges.length) : k.val < x.labels.length := by
    rw [x.labels_length]; exact k.isLt
  exact Fin.ext ((List.Nodup.getD_inj (size i) (size j) x.labels_order.1).mp h)

theorem both_corners (i : Fin x.mesh.edges.length) {p : Nat} :
    x.atCorner (x.form.left i) p ∧ x.atCorner (x.form.right i) p ↔
      p = (x.label i).1 ∨ p = (x.label i).2 := by
  have lp := (x.incident_iff (x.form.left i) i).mp (.inl rfl)
  have rp := (x.incident_iff (x.form.right i) i).mp (.inr rfl)
  constructor
  · rintro ⟨lu,ru⟩
    by_contra bad
    have no := x.lr_ne i
    have all (k : Nat) (hk : x.atCorner (x.form.left i) k) :
        k = (x.label i).1 ∨ k = (x.label i).2 ∨ k = p := by
      have lt := (x.label_bounds i).1
      unfold atCorner at hk lp lu
      omega
    have hits (k : Nat) (hk : x.atCorner (x.form.left i) k) :
        x.atCorner (x.form.right i) k := by
      rcases all k hk with rfl|rfl|rfl
      · exact rp.1
      · exact rp.2
      · exact ru
    exact x.missing no.symm ⟨hits _ (x.qa _),hits _ (x.qb _),hits _ (x.qc _)⟩
  · rintro (rfl|rfl)
    · exact ⟨lp.1,rp.1⟩
    · exact ⟨lp.2,rp.2⟩

theorem incidence {f g : x.Face} (ne : f ≠ g)
    {p q : Nat} (lt : p < q) (fp : x.atCorner f p) (gp : x.atCorner g p)
    (fq : x.atCorner f q) (gq : x.atCorner g q) :
    ∃! i, x.form.joins i f g := by
  obtain ⟨i,e⟩ := x.pair_index fp fq lt
  have hit (k : x.Face) (a : x.atCorner k p) (b : x.atCorner k q) :
      k = x.form.left i ∨ k = x.form.right i := by
    apply (x.incident_iff _ i).mpr
    rw [e]
    exact ⟨a,b⟩
  refine ⟨i,?_,?_⟩
  · rcases hit f fp fq with l|l <;> rcases hit g gp gq with r|r
    · exact (ne (l.trans r.symm)).elim
    · exact .inl ⟨l.symm,r.symm⟩
    · exact .inr ⟨r.symm,l.symm⟩
    · exact (ne (l.trans r.symm)).elim
  · intro j both
    have ends (k : Nat) (a : x.atCorner f k) (b : x.atCorner g k) :
        k = (x.label j).1 ∨ k = (x.label j).2 := by
      apply (x.both_corners j).mp
      rcases both with ⟨l,r⟩|⟨l,r⟩
      · rw [l,r]; exact ⟨a,b⟩
      · rw [l,r]; exact ⟨b,a⟩
    have u := ends p fp gp
    have v := ends q fq gq
    have w := (x.label_bounds j).1
    apply x.label_injective
    rw [e]
    exact Prod.ext (by dsimp;omega) (by dsimp;omega)

theorem index (i : Fin x.mesh.edges.length) :
    x.form.u i < x.form.vertices.length ∧ x.form.v i < x.form.vertices.length := by
  have t := x.label_bounds i
  simp only [form,List.length_map]
  exact ⟨t.1.trans t.2,t.2⟩

theorem different (i : Fin x.mesh.edges.length) :
    x.vtx (x.label i).1 ≠ x.vtx (x.label i).2 := by
  have t := x.label_bounds i
  exact fun h => t.1.ne (x.vtx_inj (t.1.trans t.2) t.2 h)

variable {x} {d : Solid x.n}
namespace Forms
variable (h : x.Forms d.plane d.offset)
include h

theorem corners (i : Fin x.mesh.edges.length) (p : V) (v : d.vertex p) :
    common d (x.form.left i) (x.form.right i) p ↔
      p = vertexAt x.form (x.form.u i) ∨ p = vertexAt x.form (x.form.v i) := by
  obtain ⟨j,hj,rfl⟩ := h.has_label v
  rw [common,h.vertex_on hj,h.vertex_on hj,x.both_corners,x.vertex_eq,x.vertex_eq]
  have t := x.label_bounds i
  exact or_congr ⟨fun e => congrArg x.vtx e,x.vtx_inj hj (t.1.trans t.2)⟩
    ⟨fun e => congrArg x.vtx e,x.vtx_inj hj t.2⟩

theorem complete (f g : x.Face) (ne : f ≠ g)
    (p : ∃ u v, u ≠ v ∧ common d f g u ∧ common d f g v) :
    ∃! i, x.form.joins i f g := by
  obtain ⟨_,_,neq,u,v⟩ := p
  obtain ⟨i,j,lt,fp,gp,fq,gq⟩ := h.common_pair neq u v
  exact x.incidence ne lt fp gp fq gq

end Forms

end
end NetSpace.Triangle.Input
