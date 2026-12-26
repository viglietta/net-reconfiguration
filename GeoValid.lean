import GeoBuild
import GeoNecessity

namespace NetSpace.Geometry
open Bloom Spatial
noncomputable section
variable {n e : Nat} {a : Mesh.Data n e} {d : Solid n}

namespace Valid
variable (h : Valid a)
include h

theorem bounded : ∃ r : ℝ, ∀ p, inside a p → Spatial.sq p ≤ r := by
  obtain ⟨x,g⟩ := h.volume
  obtain ⟨i,_⟩ := h.high x (fun f => (g f).le) 0
  obtain ⟨j,_,best⟩ := Finset.exists_max_image (Finset.univ : Finset (Index a))
    (fun i => Spatial.sq (atV a i)) ⟨i,Finset.mem_univ i⟩
  let r := Spatial.sq (atV a j)
  have bound (v : Index a) (k : Fin 3) : coord k (atV a v) * coord k (atV a v) ≤ r :=
    coord_bound _ (best _ (Finset.mem_univ v)) _
  refine ⟨r+r+r,?_⟩
  intro p hp
  have sq (k : Fin 3) : coord k p * coord k p ≤ r := by
    rcases le_total 0 (coord k p) with pos|neg
    · obtain ⟨v,_,le⟩ := h.high p hp k
      exact le_trans (mul_self_le_mul_self pos le) (bound v k)
    · obtain ⟨v,_,le⟩ := h.low p hp k
      have t := mul_self_le_mul_self (neg_nonneg.mpr neg) (neg_le_neg le)
      rw [neg_mul_neg,neg_mul_neg] at t
      exact le_trans t (bound v k)
  exact add_le_add (add_le_add (sq 0) (sq 1)) (sq 2)

theorem vertex_list (al : Aligned a d) (p : V) :
    p ∈ a.vertices.map Target.real ↔ d.vertex p := by
  rw [listed_iff]
  constructor
  · rintro ⟨i,rfl⟩
    exact (al.extreme (h.contained i)).mpr (h.extreme i)
  · intro m
    have hp := (al.feasible _).mpr m.1
    obtain ⟨i,t,_⟩ := h.high p hp 0
    exact ⟨i,((al.extreme hp).mp m _ (h.contained i) t).symm⟩

theorem full (al : Aligned a d) (f g : Fin (n+1)) (diff : f ≠ g)
    (w : ∃ p q, p ≠ q ∧ common d f g p ∧ common d f g q) : ∃! i, a.joins i f g := by
  have up (p q : V) (k : Fin 3) (cp : common d f g p) (cq : common d f g q)
      (lt : coord k p < coord k q) : ∃! i, a.joins i f g := by
    obtain ⟨i,lo,u⟩ := h.low p ((al.feasible _).mpr cp.1.1) k
    obtain ⟨j,hi,v⟩ := h.high q ((al.feasible _).mpr cq.1.1) k
    have ne : i ≠ j := by
      intro eq
      rw [eq] at u
      exact lt.not_ge (v.trans u)
    exact h.complete f g diff i j ne
      ⟨lo f ((al.zero _ _).mpr cp.1.2),lo g ((al.zero _ _).mpr cp.2.2)⟩
      ⟨hi f ((al.zero _ _).mpr cq.1.2),hi g ((al.zero _ _).mpr cq.2.2)⟩
  obtain ⟨p,q,ne,cp,cq⟩ := w
  obtain ⟨k,t⟩ := coord_ne ne
  exact (lt_or_gt_of_ne t).elim (up p q k cp cq) (up q p k cq cp)

theorem input (al : Aligned a d) (links : Wired a d) : d.Input := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := h.volume
    exact ⟨p,fun f => (al.pos f _).mp (hp f)⟩
  · obtain ⟨r,hr⟩ := h.bounded
    exact ⟨r,fun p t => hr p ((al.feasible _).mpr t)⟩
  · intro f
    obtain ⟨p,eq,hp⟩ := h.facets f
    have u : inside a p := by
      intro g
      by_cases same : g = f
      · rw [same,eq]
      · exact (hp g same).le
    exact ⟨p,⟨(al.feasible _).mp u,(al.zero f p).mp eq⟩,fun g t => (al.pos _ _).mp (hp g t)⟩
  · refine ⟨_,h.vertex_list al,?_⟩
    intro p m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact ⟨v.1,v.2.1,v.2.2,rfl⟩
  · intro j
    obtain ⟨i,ends,z⟩ := links j
    obtain ⟨l,r⟩ := h.endpoints i ends
    rw [z,h.pin i (h.fstIndex i) rfl]
    refine ⟨atV a (h.sndIndex i),(h.separation i).symm,?_⟩
    rintro _ (rfl | rfl)
    · exact ((al.on_both _ (h.contained _) _ _).mp l).symm
    · exact ((al.on_both _ (h.contained _) _ _).mp r).symm

theorem surface (al : Aligned a d) (links : Wired a d) : Surface a d := by
  refine ⟨h.input al links,al,h.vertex_list al,unique_iff.mpr h.distinct,
    h.index,h.separation,fun i => h.pin i (h.fstIndex i) rfl,h.pair,?_,h.full al⟩
  intro i p vert
  obtain ⟨j,rfl⟩ := listed_iff.mp ((h.vertex_list al p).mpr vert)
  have same (l : Index a) : j.val = l.val ↔ atV a j = atV a l :=
    ⟨fun e => congrArg (atV a) (Fin.ext e),fun e => congrArg Fin.val (h.distinct _ _ e)⟩
  rw [← al.on_both j (h.contained j),h.corners]
  exact or_congr (same (h.fstIndex i)) (same (h.sndIndex i))

end Valid

theorem valid_iff {c : Fin e → Bool} {p : Search.Packet n} (h : Mesh.Layout a c p) :
    Valid a ↔ ∃ d, Surface a d := by
  constructor
  · intro v
    obtain ⟨d,al,links⟩ := v.assemble h
    exact ⟨d,v.surface al links⟩
  · rintro ⟨d,s⟩
    exact of_surface s

end
end NetSpace.Geometry
