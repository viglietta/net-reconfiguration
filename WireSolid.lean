import HullSpec
import RouteTree

namespace NetSpace.Triangle.Input
open Bloom Spatial Search
open Bloom.Search.Binary (extract)

private theorem hinge_angle (x : Input) (norm : x.Normalized)
    {i : Fin x.mesh.edges.length} {f g : x.Face} (h : x.form.joins i f g) :
    0 < 1 + dot (norm.plane g) (norm.plane f) := by
  obtain ⟨a,b⟩ := norm.edge i f g h
  obtain ⟨p,inside⟩ := norm.volume
  have u := norm.unit f
  have v := norm.unit g
  have k : Spatial.sq (norm.plane g + norm.plane f) =
      2 * (1 + dot (norm.plane g) (norm.plane f)) := by
    simp [Spatial.sq,dot] at u v ⊢
    linear_combination u + v
  by_contra! bad
  have z : norm.plane g + norm.plane f = 0 := by
    have h0 : Spatial.sq (norm.plane g + norm.plane f) ≤ 0 := by linarith
    generalize (norm.plane g + norm.plane f) = y at h0 ⊢
    simp only [Spatial.sq,dot] at h0
    ext <;> simp <;> nlinarith [sq_nonneg y.1,sq_nonneg y.2.1,sq_nonneg y.2.2]
  have e : norm.plane g = -norm.plane f := eq_neg_of_add_eq_zero_left z
  have r := inside f
  have s := inside g
  rw [e] at b s
  simp [dot] at a b r s
  linarith

theorem assembled (x : Input) (norm : x.Normalized) {a : x.Cut} {p : Packet x.n}
    (h : Mesh.Layout x.form a p) :
    ∃ d : Solid x.n, x.Forms d.plane d.offset ∧ x.Aligned d ∧ Represents p d := by
  obtain ⟨l,h⟩ := h
  let d : Solid x.n := {
    plane := norm.plane
    offset := norm.offset
    pin := fun i => toV (x.form.pin (l i))
    tree := p.tree
    unit := norm.unit
    adjacent := fun i => x.hinge_angle norm (h.incidence i)
    child := fun i => (norm.edge _ _ _ (h.incidence i)).2
    parent := fun i => (norm.edge _ _ _ (h.incidence i)).1 }
  refine ⟨d,norm.forms,fun i => ⟨l i,h.incidence i,rfl⟩,rfl,?_,?_⟩
  · intro i
    change toV ((extract p).joints i).2 = toV (x.form.pin (l i))
    rw [h.pins]
  · intro f
    change ∃ k : ℝ, 0 < k ∧ k • toV ((extract p).planes f).1 = norm.plane f ∧
      k * (((extract p).planes f).2 : ℝ) = norm.offset f
    rw [h.planes]
    exact norm.forms f

theorem tree_layout (x : Input) (a : x.Cut) :
    (Bridge.hinges a).count true + 1 = x.mesh.faces.length ∧
      ConvexUnfolding.MaskAdapter.MaskConnected x.mesh (Bridge.hinges a) ↔
      ∃ p, Mesh.Layout x.form a p :=
  x.tree_iff_layout a x.form x.face_count (fun _ => rfl) (fun _ => rfl)

end NetSpace.Triangle.Input
