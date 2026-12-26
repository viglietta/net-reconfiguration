import HullLabels

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

def vtx (i : Nat) : V := vec (pointAt x.verts i)

theorem vec_inj : Function.Injective vec := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simpa [vec,Target.real,point] using h

theorem vertex_eq (i : Nat) : vertexAt x.form i = x.vtx i := by
  simp [vertexAt,form,vtx,vec,verts,pointAt,List.getD_eq_getElem?_getD]
  cases (points x.data)[i]? <;> rfl

theorem pin_eq (i : Fin x.mesh.edges.length) :
    toV (x.form.pin i) = x.vtx (x.label i).1 := rfl

theorem vtx_inj {i j : Nat} (hi : i < x.verts.length) (hj : j < x.verts.length)
    (e : x.vtx i = x.vtx j) : i = j :=
  pointAt_index_injective _ x.verts_ok.2 _ _ hi hj (vec_inj e)

theorem vertices_nodup : (x.form.vertices.map Target.real).Nodup := by
  change ((x.verts.map point).map Target.real).Nodup
  rw [List.map_map]
  exact x.verts_ok.2.map vec_inj

theorem corner_triangle (f : x.Face) (a b c : ℝ) :
    x.bary f a b c =
      a • x.vtx (x.facet f).a + b • x.vtx (x.facet f).b + c • x.vtx (x.facet f).c := by
  rw [bary,triangle_eq]; rfl

theorem oriented (f : x.Face) :
    sq3 (BinaryTarget.normal x.verts (x.facet f)) ≠ 0 ∧
    ∀ i, i < x.verts.length →
      dot3 (out x.verts (x.facet f)) (pointAt x.verts i) ≤ (x.form.planes f).2 := by
  have s := ((hullFacets_membership _ _ x.scan _).mp (x.facet_mem f)).2
  simp only [supporting,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at s
  refine ⟨s.1,?_⟩
  intro i hi
  let F := x.facet f
  let a := pointAt x.verts F.a
  let N := BinaryTarget.normal x.verts F
  let p := pointAt x.verts i
  change dot3 (out x.verts F) p ≤ dot3 (out x.verts F) a
  have m : dot3 N (sub3 p a) ∈ signs x.verts F :=
    List.mem_map.mpr ⟨p,pointAt_mem _ _ hi,rfl⟩
  unfold out
  split
  · rename_i h
    have q := of_decide_eq_true (List.all_eq_true.mp h _ m)
    rw [dot3_difference] at q
    exact sub_nonpos.mp q
  · rename_i h
    have w := s.2.resolve_right h
    have q := of_decide_eq_true (List.all_eq_true.mp w _ m)
    rw [dot3_difference] at q
    change dot3 ⟨-N.x,-N.y,-N.z⟩ p ≤ dot3 ⟨-N.x,-N.y,-N.z⟩ a
    simp only [dot3] at q ⊢
    linarith

theorem support_zero (f : x.Face) {i : Nat} (hi : i < x.verts.length) :
    dot3 (BinaryTarget.normal x.verts (x.facet f))
        (sub3 (pointAt x.verts i) (pointAt x.verts (x.facet f).a)) = 0 ↔ x.atCorner f i := by
  let F := x.facet f
  let a := pointAt x.verts F.a
  let b := pointAt x.verts F.b
  let c := pointAt x.verts F.c
  let n := BinaryTarget.normal x.verts F
  have hnb : dot3 n (sub3 b a) = 0 := cross3_dot_left _ _
  have hnc : dot3 n (sub3 c a) = 0 := cross3_dot_right _ _
  have hna : dot3 n (sub3 a a) = 0 := by simp [sub3,dot3]
  have valid : F.a < F.b ∧ F.b < F.c ∧ F.c < x.verts.length := x.facet_valid f
  have ha : F.a < x.verts.length := by omega
  have hb : F.b < x.verts.length := by omega
  have hc : F.c < x.verts.length := valid.2.2
  have inj := pointAt_index_injective x.verts x.verts_ok.2
  let zs := x.verts.filter (fun p => decide (dot3 n (sub3 p a) = 0))
  have hz := hullFacets_zero_count _ _ x.scan F (x.facet_mem f)
  have len : zs.length = 3 := by
    simpa [exactlyThreeZeros,signs,List.filter_map,Function.comp_def,zs,a,n] using hz
  constructor
  · intro z
    have eq := three_members zs len a b c (pointAt x.verts i)
      (fun e => valid.1.ne (inj _ _ ha hb e))
      (fun e => (lt_trans valid.1 valid.2.1).ne (inj _ _ ha hc e))
      (fun e => valid.2.1.ne (inj _ _ hb hc e))
      (List.mem_filter.mpr ⟨pointAt_mem _ _ ha,decide_eq_true hna⟩)
      (List.mem_filter.mpr ⟨pointAt_mem _ _ hb,decide_eq_true hnb⟩)
      (List.mem_filter.mpr ⟨pointAt_mem _ _ hc,decide_eq_true hnc⟩)
      (List.mem_filter.mpr ⟨pointAt_mem _ _ hi,decide_eq_true z⟩)
    exact eq.imp (inj _ _ hi ha) (Or.imp (inj _ _ hi hb) (inj _ _ hi hc))
  · rintro (rfl|rfl|rfl)
    · exact hna
    · exact hnb
    · exact hnc

theorem support_q (f : x.Face) {i : Nat} (hi : i < x.verts.length) :
    dot3 (out x.verts (x.facet f)) (pointAt x.verts i) = (x.form.planes f).2 ↔
      x.atCorner f i := by
  let F := x.facet f
  let a := pointAt x.verts F.a
  let n := BinaryTarget.normal x.verts F
  let p := pointAt x.verts i
  change dot3 (out x.verts F) p = dot3 (out x.verts F) a ↔ _
  rw [← support_zero x f hi,dot3_difference,sub_eq_zero]
  unfold out
  split
  · exact Iff.rfl
  · change dot3 ⟨-n.x,-n.y,-n.z⟩ p = dot3 ⟨-n.x,-n.y,-n.z⟩ a ↔ dot3 n p = dot3 n a
    simp only [dot3]
    constructor <;> intro h <;> linarith

theorem vec_dot (p q : Q3) : dot (vec p) (vec q) = (dot3 p q : ℝ) := by
  simp [dot,vec,Target.real,point,dot3]

theorem form_plane (f : x.Face) : toV (x.form.planes f).1 = vec (out x.verts (x.facet f)) := rfl

theorem dot_scale (p q : V) (k : ℝ) : dot (k • p) q = k * dot p q := by
  simp [dot];ring

variable {x} {plane : x.Face → V} {offset : x.Face → ℝ}
theorem Forms.supports (h : x.Forms plane offset) (f : x.Face) {i : Nat}
    (hi : i < x.verts.length) :
    dot (plane f) (x.vtx i) ≤ offset f ∧
    (dot (plane f) (x.vtx i) = offset f ↔ x.atCorner f i) := by
  obtain ⟨k,pos,e,t⟩ := h f
  rw [← e,← t,dot_scale,form_plane,vtx,vec_dot,mul_le_mul_iff_right₀ pos,
    mul_right_inj' pos.ne']
  constructor
  · exact_mod_cast (x.oriented f).2 i hi
  · exact_mod_cast x.support_q f hi

end
end NetSpace.Triangle.Input
