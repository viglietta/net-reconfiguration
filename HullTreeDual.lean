import HullSurface

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

def neighboring (f g : x.Face) := ∃ i, x.form.joins i f g

private theorem translate (p o v u : V) (z t : ℝ) :
    gap u z (p+t • (v-o)) = gap u z p - t*gap u z o + t*gap u z v := by
  simp [gap,dot]
  ring

variable {x} {plane : x.Face → V} {offset : x.Face → ℝ}

theorem Forms.all_faces (h : x.Forms plane offset)
    (p o : V) (t : ℝ) (f : x.Face)
    (at_f : gap (plane f) (offset f) p = t*gap (plane f) (offset f) o)
    (adj : ∀ g, x.neighboring g f →
      t*gap (plane g) (offset g) o ≤ gap (plane g) (offset g) p) :
    ∀ g, t*gap (plane g) (offset g) o ≤ gap (plane g) (offset g) p := by
  have on : gap (plane f) (offset f) (p+t • (x.vtx (x.fa f)-o)) = 0 := by
    rw [translate,at_f,h.zero (x.qa f)]
    ring
  have eq := (sub_eq_zero.mp on).symm
  obtain ⟨a,b,c,sum,bary⟩ := x.on_coordinates h (f:=f) (p:=p+t • (x.vtx (x.fa f)-o)) eq
  have linear (g : x.Face) :
      gap (plane g) (offset g) p - t*gap (plane g) (offset g) o =
        (a-t)*gap (plane g) (offset g) (x.vtx (x.fa f)) +
        b*gap (plane g) (offset g) (x.vtx (x.fb f)) +
        c*gap (plane g) (offset g) (x.vtx (x.fc f)) := by
    have e := translate p o (x.vtx (x.fa f)) (plane g) (offset g) t
    rw [bary,x.bary_gap f _ _ sum] at e
    linear_combination -e
  have pa : 0 ≤ a-t := by
    obtain ⟨g,ne,no,u,v⟩ := x.oppositeA f
    have d := (x.incidence ne (x.facet_valid f).2.1 u (x.qb f) v (x.qc f)).exists
    have e := sub_nonneg.mpr (adj g d)
    rw [linear,h.zero u,h.zero v,mul_zero,mul_zero,add_zero,add_zero] at e
    exact nonneg_of_mul_nonneg_left e (h.positive (x.qa f) no)
  have pb : 0 ≤ b := by
    obtain ⟨g,ne,u,no,v⟩ := x.oppositeB f
    have d := (x.incidence ne ((x.facet_valid f).1.trans (x.facet_valid f).2.1)
      u (x.qa f) v (x.qc f)).exists
    have e := sub_nonneg.mpr (adj g d)
    rw [linear,h.zero u,h.zero v,mul_zero,mul_zero,add_zero,zero_add] at e
    exact nonneg_of_mul_nonneg_left e (h.positive (x.qb f) no)
  have pc : 0 ≤ c := by
    obtain ⟨g,ne,u,v,no⟩ := x.oppositeC f
    have d := (x.incidence ne (x.facet_valid f).1 u (x.qa f) v (x.qb f)).exists
    have e := sub_nonneg.mpr (adj g d)
    rw [linear,h.zero u,h.zero v,mul_zero,mul_zero,zero_add,zero_add] at e
    exact nonneg_of_mul_nonneg_left e (h.positive (x.qc f) no)
  intro g
  apply sub_nonneg.mp
  rw [linear]
  exact add_nonneg (add_nonneg (mul_nonneg pa (h.nonneg g (x.qa f)))
    (mul_nonneg pb (h.nonneg g (x.qb f)))) (mul_nonneg pc (h.nonneg g (x.qc f)))

theorem dual_connected (x : Input) (f g : x.Face) : Bloom.Walk x.neighboring f g := by
  classical
  obtain ⟨d⟩ := x.normalized
  obtain ⟨o,ho⟩ := d.volume
  let p := x.bary f (1/3) (1/3) (1/3)
  have hp : x.openTriangle f p :=
    ⟨_,_,_,by norm_num,by norm_num,by norm_num,by norm_num,rfl⟩
  let G (j : x.Face) := gap (d.plane j) (d.offset j)
  have pos (j : x.Face) : 0 < G j o := sub_pos.mpr (ho j)
  have off (j : x.Face) (ne : j ≠ f) : 0 < G j p := sub_pos.mpr (d.forms.inside hp j ne)
  have on : G f p = 0 :=
    sub_eq_zero.mpr (d.forms.on_plane f (a:=1/3) (b:=1/3) (c:=1/3) (by norm_num)).symm
  let S := Finset.univ.filter fun j => Bloom.Walk x.neighboring j g
  have mem (j : x.Face) : j ∈ S ↔ Bloom.Walk x.neighboring j g := by simp [S]
  let r (j : x.Face) := G j p / G j o
  obtain ⟨j,hj,minimal⟩ := Finset.exists_min_image S r ⟨g,(mem g).mpr (.stay g)⟩
  have walk := (mem j).mp hj
  by_cases e : j = f
  · exact e ▸ walk
  have eq : G j p = r j * G j o := (div_mul_cancel₀ _ (pos j).ne').symm
  have near (k) (i : x.neighboring k j) : r j * G k o ≤ G k p :=
    (le_div_iff₀ (pos k)).mp (minimal k ((mem k).mpr (.step i walk)))
  have all : r j * G f o ≤ G f p := d.forms.all_faces p o (r j) j eq near f
  have strict := mul_pos (div_pos (off j e) (pos j)) (pos f)
  exact ((not_lt_of_ge (all.trans_eq on)) strict).elim

end
end NetSpace.Triangle.Input
