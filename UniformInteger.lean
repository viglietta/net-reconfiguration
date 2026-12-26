import UniformInput

namespace NetSpace
open Bridge Bloom Spatial

def Instance.integerVertices (u : Instance) :=
  ∀ v ∈ u.mesh.vertices, Integral.Z v.1 ∧ Integral.Z v.2.1 ∧ Integral.Z v.2.2

def Instance.integerTriangles (u : Instance) :=
  u.integerVertices ∧
  ∀ d : Solid u.n, Surface u.mesh d → ∀ f, ∃ v w y : V, ∃ k : ℤ, 0 < k ∧
    Spatial.sq (cross (w-v) (y-v)) = (2*(k:ℝ))^2 ∧
    ∀ p, d.onFace f p ↔ ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c=1 ∧
      p = a • v + b • w + c • y

namespace Triangle.Input
open ConvexUnfolding BinaryTarget RationalArea SpatialDevelopmentCertificate HullEdgeIncidence

theorem area_square (t : SpatialTriangle) {q : Rat} (ok : AreaCertificate t q) :
    Spatial.sq (cross (vec t.b - vec t.a) (vec t.c - vec t.a)) = (q:ℝ)^2 := by
  rw [pow_two,← Rat.cast_mul,ok.2]
  simp [Spatial.sq,dot,cross,vec,point,Target.real,sideU,sideV,sq3,dot3,cross3,sub3]

theorem integral_area (x : Input) (h : Integral.Lattice x.data) (f : x.Face) :
    ∃ k : ℤ, 0 < k ∧
      Spatial.sq (cross (vec (x.triangle f).b - vec (x.triangle f).a)
        (vec (x.triangle f).c - vec (x.triangle f).a)) = (2*(k:ℝ))^2 := by
  have rows := (meshFromData_decomposition _ _ x.good).2.1
  have size : f.val < x.data.faces.length := by
    have e := x.face_count
    rw [rows,List.length_map] at e
    rw [← e]
    exact f.isLt
  let code := x.data.faces[f.val]
  have mem : code ∈ x.data.faces := List.getElem_mem _
  obtain ⟨pos,cert⟩ := x.geometry.2.2.2 code mem
  obtain ⟨k,z⟩ := h.2 code mem
  rw [z] at pos
  have kp : 0 < (k:ℚ) := by linarith
  refine ⟨k,by exact_mod_cast kp,?_⟩
  have tri : x.triangle f = (spatialFace (points x.data) code).triangle := by
    change (MaskAdapter.faceAt ⟨x.mesh.faces,x.mesh.edges⟩ f.val).triangle = _
    rw [rows,MeshValidationComplete.mapped_faceAt _ _ _ size]
  rw [tri,area_square _ cert,z]
  norm_cast

theorem integral (x : Input) (h : Integral.Lattice x.data) : x.expand.integerTriangles := by
  constructor
  · intro v hv
    change v ∈ (points x.data).map point at hv
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp hv
    exact h.1 q mem
  · intro d s f
    obtain ⟨k,pos,area⟩ := x.integral_area h f
    exact ⟨_,_,_,k,pos,area,x.onFace_iff s f⟩

end Triangle.Input
end NetSpace
