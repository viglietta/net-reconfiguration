import GeoChecks
import HullVertex

namespace NetSpace.Geometry
open Bloom Spatial
noncomputable section
variable {n e : Nat} {a : Mesh.Data n e} {d : Solid n} {p q : V}

theorem atV_get (a : Mesh.Data n e) (i : Index a) :
    atV a i = Target.real a.vertices[i.val] := by
  simp [atV,vertexAt,List.getD]

theorem listed_iff : p ∈ a.vertices.map Target.real ↔ ∃ i : Index a, atV a i = p := by
  rw [List.mem_map]
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem h
    exact ⟨⟨i,hi⟩,by rw [atV_get]; exact congrArg Target.real eq⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,List.getElem_mem i.isLt,(atV_get a i).symm⟩

theorem unique_iff :
    (a.vertices.map Target.real).Nodup ↔ ∀ i j, atV a i = atV a j → i = j := by
  rw [List.Nodup,List.pairwise_iff_getElem]
  simp only [List.length_map,List.getElem_map]
  constructor
  · intro h i j eq
    rw [atV_get,atV_get] at eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt | t | gt
    · exact False.elim (h _ _ i.isLt j.isLt lt eq)
    · exact t
    · exact False.elim (h _ _ j.isLt i.isLt gt eq.symm)
  · intro h i j hi hj lt eq
    exact (ne_of_lt lt) (congrArg Fin.val (h ⟨i,hi⟩ ⟨j,hj⟩ (by rw [atV_get,atV_get]; exact eq)))

def Aligned (a : Mesh.Data n e) (d : Solid n) :=
  ∀ f, ∃ k : ℝ, 0 < k ∧ k • toV (a.planes f).1 = d.plane f ∧ k * ((a.planes f).2 : ℝ) = d.offset f

namespace Aligned
variable (h : Aligned a d)
include h

theorem changes (f : Fin (n+1)) (p : V) :
    ∃ k : ℝ, 0 < k ∧ d.offset f - dot (d.plane f) p = k * gap a f p := by
  obtain ⟨k,t,w,b⟩ := h f
  refine ⟨k,t,?_⟩
  rw [← w,← b]
  simp [gap,dot]
  ring

theorem pos (f : Fin (n+1)) (p : V) :
    0 < gap a f p ↔ dot (d.plane f) p < d.offset f := by
  obtain ⟨k,t,l⟩ := h.changes f p
  conv => rhs; rw [← sub_pos,l,mul_pos_iff_of_pos_left t]

theorem zero (f : Fin (n+1)) (p : V) :
    gap a f p = 0 ↔ dot (d.plane f) p = d.offset f := by
  obtain ⟨k,t,l⟩ := h.changes f p
  conv => rhs; rw [eq_comm,← sub_eq_zero,l,mul_eq_zero]
  simp [t.ne']

theorem feasible (p : V) : inside a p ↔ d.contains p := by
  unfold inside Solid.contains
  apply forall_congr'
  intro f
  obtain ⟨k,t,l⟩ := h.changes f p
  conv => rhs; rw [← sub_nonneg,l,mul_nonneg_iff_of_pos_left t]

theorem preserve (u : inside a p) (v : inside a q) :
    keeps a p q ↔ Triangle.Input.preserves d p q := by
  constructor
  · intro k f m
    exact ⟨(h.feasible _).mp v,(h.zero _ _).mp (k _ ((h.zero _ _).mpr m.2))⟩
  · intro k f m
    exact (h.zero _ _).mpr (k _ ⟨(h.feasible _).mp u,(h.zero _ _).mp m⟩).2

theorem extreme (u : inside a p) :
    d.vertex p ↔ ∀ q, inside a q → keeps a p q → p = q := by
  rw [Triangle.Input.vertex_test _ ((h.feasible _).mp u)]
  exact ⟨fun b q v k => b q ((h.feasible _).mp v) ((h.preserve u v).mp k),
    fun b q v k => b q ((h.feasible _).mpr v) ((h.preserve u ((h.feasible _).mpr v)).mpr k)⟩

theorem on_both (i : Index a) (u : inside a (atV a i)) (f g : Fin (n+1)) :
    shared a f g i ↔ common d f g (atV a i) := by
  simp [shared,common,Solid.onFace,h.zero,(h.feasible _).mp u]

end Aligned

theorem coord_ne (ne : p ≠ q) : ∃ k, coord k p ≠ coord k q := by
  by_contra! h
  exact ne (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))

theorem coord_line (p u : V) (k : Fin 3) (t : ℝ) :
    coord k (p + t • u) = coord k p + t * coord k u := by
  unfold coord
  split_ifs <;> rfl

theorem coord_bound {r : ℝ} (u : V) (h : Spatial.sq u ≤ r) (k : Fin 3) :
    coord k u * coord k u ≤ r := by
  apply le_trans _ h
  unfold Spatial.sq dot coord
  split_ifs <;> linarith [mul_self_nonneg u.1,mul_self_nonneg u.2.1,mul_self_nonneg u.2.2]

end
end NetSpace.Geometry
