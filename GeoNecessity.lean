import GeoRay

namespace NetSpace.Geometry
open Bloom Spatial
noncomputable section
variable {n e : Nat} {a : Mesh.Data n e} {d : Solid n}

theorem of_surface (h : Surface a d) : Valid a := by
  have al : Aligned a d := h.forms
  have nd := unique_iff.mp h.distinct
  have vert (i : Index a) : d.vertex (atV a i) := h.vertex i.isLt
  have contained (i : Index a) := (al.feasible _).mpr (vert i).1
  have extremum (p : V) (hp : inside a p) (k : Fin 3) (b : ℝ) :
      ∃ i, keeps a p (atV a i) ∧ b * coord k p ≤ b * coord k (atV a i) := by
    obtain ⟨q,hq,s,w⟩ := supporting_vertex h.solid ((al.feasible _).mp hp) k b
    obtain ⟨i,rfl⟩ := listed_iff.mp ((h.listed q).mpr hq)
    exact ⟨i,(al.preserve hp (contained i)).mpr s,w⟩
  refine ⟨?_,?_,nd,contained,fun i => (al.extreme (contained i)).mp (vert i),?_,?_,
    h.index,?_,?_,h.pair,?_,?_⟩
  · obtain ⟨p,hp⟩ := h.solid.volume
    exact ⟨p,fun f => (al.pos _ _).mpr (hp f)⟩
  · intro f
    obtain ⟨p,u,m⟩ := h.solid.facets f
    exact ⟨p,(al.zero _ _).mpr u.2,fun g ne => (al.pos _ _).mpr (m g ne)⟩
  · intro p hp k
    simpa using extremum p hp k 1
  · intro p hp k
    simpa using extremum p hp k (-1)
  · exact fun i e => h.ends i (congrArg (vertexAt a) e)
  · intro i j e
    rw [h.pin,e]
    rfl
  · intro i j
    let u : Index a := ⟨a.u i,(h.index i).1⟩
    let v : Index a := ⟨a.v i,(h.index i).2⟩
    have same (l : Index a) : atV a j = atV a l ↔ j.val = l.val :=
      ⟨fun e => congrArg Fin.val (nd _ _ e),fun e => congrArg (atV a) (Fin.ext e)⟩
    rw [al.on_both j (contained j),h.corners i _ (vert j)]
    exact or_congr (same u) (same v)
  · intro f g ne i j different ci cj
    exact h.complete f g ne ⟨_,_,fun eq => different (nd i j eq),
      (al.on_both i (contained i) _ _).mp ci,(al.on_both j (contained j) _ _).mp cj⟩

end
end NetSpace.Geometry
