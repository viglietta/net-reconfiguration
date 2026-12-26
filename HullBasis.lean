import HullGap

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

theorem cross_sq (f : x.Face) :
    0 < Spatial.sq (vec (BinaryTarget.normal x.verts (x.facet f))) := by
  have p := (x.oriented f).1
  apply lt_of_le_of_ne (Spatial.nonneg _)
  unfold Spatial.sq
  rw [vec_dot]
  exact_mod_cast p.symm

theorem plane_sq (f : x.Face) :
    0 < Spatial.sq (toV (x.form.planes f).1) := by
  rw [form_plane,out]
  split
  · exact x.cross_sq f
  · generalize e : BinaryTarget.normal x.verts (x.facet f) = p
    have h := x.cross_sq f
    rw [e] at h
    simpa [Spatial.sq,dot,vec,Target.real,point] using h

theorem normalized (x : Input) : Nonempty x.Normalized := by
  let k (f : x.Face) := (Real.sqrt (Spatial.sq (toV (x.form.planes f).1)))⁻¹
  have pos (f : x.Face) : 0 < k f := inv_pos.mpr (Real.sqrt_pos.mpr (x.plane_sq f))
  let plane (f : x.Face) := k f • toV (x.form.planes f).1
  let offset (f : x.Face) := k f * (x.form.planes f).2
  have h : x.Forms plane offset := fun f => ⟨k f,pos f,rfl,rfl⟩
  refine ⟨⟨plane,offset,?_,h,h.volume,h.edge⟩⟩
  intro f
  have q (p : V) (r : ℝ) : Spatial.sq (r • p) = r^2 * Spatial.sq p := by
    simp [Spatial.sq,dot];ring
  unfold plane
  rw [q]
  unfold k
  rw [inv_pow,Real.sq_sqrt (x.plane_sq _).le,inv_mul_cancel₀ (x.plane_sq _).ne']

private theorem basis (u v w : V) :
    Spatial.sq (cross u v) • w =
      dot (cross u v) (cross w v) • u + dot (cross u v) (cross u w) • v +
      dot (cross u v) w • cross u v := by
  ext <;> simp [Spatial.sq,dot,cross] <;> ring

theorem coordinates {u v w : V} (pos : 0 < Spatial.sq (cross u v))
    (h : dot (cross u v) w = 0) : ∃ b c : ℝ, w = b • u + c • v := by
  have e := basis u v w
  rw [h,zero_smul,add_zero] at e
  have t := congrArg (fun z : V => (Spatial.sq (cross u v))⁻¹ • z) e
  simp only [smul_add,smul_smul,inv_mul_cancel₀ pos.ne',one_smul] at t
  exact ⟨_,_,t⟩

theorem vec_normal (f : x.Face) :
    vec (BinaryTarget.normal x.verts (x.facet f)) =
      cross (x.vtx (x.fb f) - x.vtx (x.fa f)) (x.vtx (x.fc f) - x.vtx (x.fa f)) := by
  simp [vec,BinaryTarget.normal,vtx,cross3,sub3,cross,point,Target.real,fa,fb,fc]

theorem on_coordinates {plane : x.Face → V} {offset : x.Face → ℝ}
    (h : x.Forms plane offset) {f : x.Face} {p : V} (e : dot (plane f) p = offset f) :
    ∃ a b c : ℝ, a+b+c = 1 ∧ p = x.bary f a b c := by
  have u : dot (plane f) (x.vtx (x.fa f)) = offset f :=
    (h.supports _ (x.corner_index (x.qa f))).2.mpr (x.qa f)
  obtain ⟨k,pos,t,_⟩ := h f
  have v : dot (plane f) (p - x.vtx (x.fa f)) = 0 := by
    simp [dot] at e u ⊢
    linarith
  rw [← t,dot_scale,mul_eq_zero] at v
  have w := v.resolve_left pos.ne'
  rw [form_plane,out] at w
  have zero : dot (vec (BinaryTarget.normal x.verts (x.facet f))) (p - x.vtx (x.fa f)) = 0 := by
    split at w
    · exact w
    · generalize BinaryTarget.normal x.verts (x.facet f) = q at w ⊢
      simp [dot,vec,Target.real,point] at w ⊢
      linarith
  have sq := x.cross_sq f
  rw [vec_normal] at zero sq
  obtain ⟨b,c,eq⟩ := coordinates sq zero
  refine ⟨1-b-c,b,c,by ring,?_⟩
  rw [x.corner_triangle]
  rw [sub_eq_iff_eq_add.mp eq]
  unfold fa fb fc
  ext <;> simp <;> ring

end
end NetSpace.Triangle.Input
