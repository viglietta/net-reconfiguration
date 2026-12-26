import HullSupport

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

abbrev fa (f : x.Face) := (x.facet f).a
abbrev fb (f : x.Face) := (x.facet f).b
abbrev fc (f : x.Face) := (x.facet f).c

theorem qa (f : x.Face) : x.atCorner f (x.fa f) := .inl rfl
theorem qb (f : x.Face) : x.atCorner f (x.fb f) := .inr (.inl rfl)
theorem qc (f : x.Face) : x.atCorner f (x.fc f) := .inr (.inr rfl)

theorem oppositeA (f : x.Face) :
    ∃ g, g ≠ f ∧ ¬x.atCorner g (x.fa f) ∧ x.atCorner g (x.fb f) ∧ x.atCorner g (x.fc f) := by
  obtain ⟨g,h,b,c⟩ := x.neighbor (x.qb f) (x.qc f) (x.facet_valid f).2.1
  exact ⟨g,h,fun a => x.missing h ⟨a,b,c⟩,b,c⟩

theorem oppositeB (f : x.Face) :
    ∃ g, g ≠ f ∧ x.atCorner g (x.fa f) ∧ ¬x.atCorner g (x.fb f) ∧ x.atCorner g (x.fc f) := by
  obtain ⟨g,h,a,c⟩ := x.neighbor (x.qa f) (x.qc f) ((x.facet_valid f).1.trans (x.facet_valid f).2.1)
  exact ⟨g,h,a,fun b => x.missing h ⟨a,b,c⟩,c⟩

theorem oppositeC (f : x.Face) :
    ∃ g, g ≠ f ∧ x.atCorner g (x.fa f) ∧ x.atCorner g (x.fb f) ∧ ¬x.atCorner g (x.fc f) := by
  obtain ⟨g,h,a,b⟩ := x.neighbor (x.qa f) (x.qb f) (x.facet_valid f).1
  exact ⟨g,h,a,b,fun c => x.missing h ⟨a,b,c⟩⟩

def gap (u : V) (z : ℝ) (p : V) := z - dot u p

theorem bary_gap (f : x.Face) (u : V) (z : ℝ) {a b c : ℝ} (sum : a+b+c=1) :
    gap u z (x.bary f a b c) =
      a * gap u z (x.vtx (x.fa f)) +
      b * gap u z (x.vtx (x.fb f)) +
      c * gap u z (x.vtx (x.fc f)) := by
  rw [corner_triangle]
  simp only [gap,dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,fa,fb,fc]
  linear_combination -z * sum

theorem midpoint_gap (u : V) (z : ℝ) (p q : V) :
    gap u z ((2:ℝ)⁻¹ • (p+q)) = (gap u z p + gap u z q)/2 := by
  simp [gap,dot];ring

variable {x} {plane : x.Face → V} {offset : x.Face → ℝ}
namespace Forms
variable (h : x.Forms plane offset)
include h

theorem nonneg (g : x.Face) {f : x.Face} {i : Nat} (a : x.atCorner f i) :
    0 ≤ gap (plane g) (offset g) (x.vtx i) :=
  sub_nonneg.mpr (h.supports _ (x.corner_index a)).1

theorem zero {f : x.Face} {i : Nat} (a : x.atCorner f i) :
    gap (plane f) (offset f) (x.vtx i) = 0 :=
  sub_eq_zero.mpr (((h.supports _ (x.corner_index a)).2.mpr a).symm)

theorem positive {f g : x.Face} {i : Nat} (a : x.atCorner f i) (miss : ¬x.atCorner g i) :
    0 < gap (plane g) (offset g) (x.vtx i) := by
  obtain ⟨le,eq⟩ := h.supports g (x.corner_index a)
  exact sub_pos.mpr (lt_of_le_of_ne le (mt eq.mp miss))

theorem on_plane (f : x.Face) {a b c : ℝ} (sum : a+b+c=1) :
    dot (plane f) (x.bary f a b c) = offset f := by
  apply Eq.symm
  apply sub_eq_zero.mp
  change gap _ _ _ = 0
  rw [x.bary_gap f _ _ sum,h.zero (x.qa f),h.zero (x.qb f),h.zero (x.qc f)]
  ring

theorem contains {f : x.Face} {p : V} (t : x.closedTriangle f p) (g : x.Face) :
    dot (plane g) p ≤ offset g := by
  obtain ⟨a,b,c,pa,pb,pc,s,rfl⟩ := t
  apply sub_nonneg.mp
  change 0 ≤ gap _ _ _
  rw [x.bary_gap f _ _ s]
  exact add_nonneg (add_nonneg (mul_nonneg pa (h.nonneg g (x.qa f)))
    (mul_nonneg pb (h.nonneg g (x.qb f)))) (mul_nonneg pc (h.nonneg g (x.qc f)))

theorem inside {f : x.Face} {p : V} (t : x.openTriangle f p) (g : x.Face) (ne : g ≠ f) :
    dot (plane g) p < offset g := by
  obtain ⟨a,b,c,pa,pb,pc,s,rfl⟩ := t
  apply sub_pos.mp
  change 0 < gap _ _ _
  rw [x.bary_gap f _ _ s]
  have u := mul_nonneg pa.le (h.nonneg g (x.qa f))
  have v := mul_nonneg pb.le (h.nonneg g (x.qb f))
  have w := mul_nonneg pc.le (h.nonneg g (x.qc f))
  by_cases ha : x.atCorner g (x.fa f)
  · by_cases hb : x.atCorner g (x.fb f)
    · have p := mul_pos pc (h.positive (x.qc f) (g:=g) (fun z => x.missing ne ⟨ha,hb,z⟩))
      exact add_pos_of_nonneg_of_pos (add_nonneg u v) p
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos u (mul_pos pb (h.positive (x.qb f) hb))) w
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos pa (h.positive (x.qa f) ha)) v) w

theorem volume : ∃ p, ∀ f, dot (plane f) p < offset f := by
  let f : x.Face := 0
  obtain ⟨g,ne,_⟩ := x.oppositeA f
  let p (k : x.Face) := x.bary k (1/3) (1/3) (1/3)
  have lt (k : x.Face) : x.openTriangle k (p k) :=
    ⟨_,_,_,by norm_num,by norm_num,by norm_num,by norm_num,rfl⟩
  have le (k : x.Face) : x.closedTriangle k (p k) :=
    ⟨_,_,_,by norm_num,by norm_num,by norm_num,by norm_num,rfl⟩
  refine ⟨(2:ℝ)⁻¹ • (p f + p g),?_⟩
  intro k
  apply sub_pos.mp
  change 0 < gap _ _ _
  rw [midpoint_gap]
  apply half_pos
  by_cases e : k = f
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (h.contains (le f) k))
      (sub_pos.mpr (h.inside (lt g) k (e ▸ ne.symm)))
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (h.inside (lt f) k e))
      (sub_nonneg.mpr (h.contains (le g) k))

theorem edge (i : Fin x.mesh.edges.length) (f g : x.Face) (j : x.form.joins i f g) :
    dot (plane f) (toV (x.form.pin i)) = offset f ∧
    dot (plane g) (toV (x.form.pin i)) = offset g := by
  have e (k : x.Face) (u : k = x.form.left i ∨ k = x.form.right i) :
      dot (plane k) (x.vtx (x.label i).1) = offset k :=
    (h.supports _ ((x.label_bounds i).1.trans (x.label_bounds i).2)).2.mpr
      (((x.incident_iff k i).mp u).1)
  rw [x.pin_eq]
  rcases j with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨e _ (.inl rfl),e _ (.inr rfl)⟩
  · exact ⟨e _ (.inr rfl),e _ (.inl rfl)⟩

end Forms

end
end NetSpace.Triangle.Input
