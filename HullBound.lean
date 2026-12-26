import HullFaces
import FlatBound

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open HullVertices HullFacetUniqueness HullEdgeIncidence TriangleEdges
open Bloom Spatial
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable (x : Input)

private theorem spread (A B C : V) {a b c : ℝ} (s : a+b+c=1) :
    Spatial.sq (a • A + b • B + c • C) +
      a*b*Spatial.sq (A-B) + b*c*Spatial.sq (B-C) + a*c*Spatial.sq (A-C) =
      a*Spatial.sq A + b*Spatial.sq B + c*Spatial.sq C := by
  have e : Spatial.sq (a • A + b • B + c • C) +
      a*b*Spatial.sq (A-B) + b*c*Spatial.sq (B-C) + a*c*Spatial.sq (A-C) =
      (a+b+c)*(a*Spatial.sq A + b*Spatial.sq B + c*Spatial.sq C) := by
    simp [Spatial.sq,dot];ring
  rw [e,s,one_mul]

private theorem bound3 (A B C : V) {a b c M : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (s : a+b+c=1) (u : Spatial.sq A ≤ M) (v : Spatial.sq B ≤ M) (w : Spatial.sq C ≤ M) :
    Spatial.sq (a • A + b • B + c • C) ≤ M := by
  have i := mul_nonneg (mul_nonneg pa pb) (Spatial.nonneg (A-B))
  have j := mul_nonneg (mul_nonneg pb pc) (Spatial.nonneg (B-C))
  have k := mul_nonneg (mul_nonneg pa pc) (Spatial.nonneg (A-C))
  have e := spread A B C s
  have l := add_le_add (add_le_add (mul_le_mul_of_nonneg_left u pa)
    (mul_le_mul_of_nonneg_left v pb)) (mul_le_mul_of_nonneg_left w pc)
  rw [← add_mul,← add_mul,s,one_mul] at l
  linarith

theorem rim_bound (x : Input) {d : Solid x.n} (h : x.Forms d.plane d.offset) :
    ∃ M, ∀ f p, d.onFace f p → Spatial.sq p ≤ M := by
  obtain ⟨i,_,k⟩ := Finset.exists_max_image (Finset.range x.verts.length)
    (fun i => Spatial.sq (x.vtx i)) (by
      refine ⟨0,Finset.mem_range.mpr ?_⟩
      have := x.verts_ok.1
      omega)
  refine ⟨Spatial.sq (x.vtx i),?_⟩
  intro f p hp
  obtain ⟨a,b,c,pa,pb,pc,s,rfl⟩ := (h.closed f p).mp hp
  rw [x.corner_triangle]
  exact bound3 _ _ _ pa pb pc s (k _ (Finset.mem_range.mpr (x.corner_index (x.qa f))))
    (k _ (Finset.mem_range.mpr (x.corner_index (x.qb f))))
    (k _ (Finset.mem_range.mpr (x.corner_index (x.qc f))))

theorem bounded (x : Input) {d : Solid x.n} (h : x.Forms d.plane d.offset) :
    ∃ M, ∀ p, d.contains p → Spatial.sq p ≤ M := by
  obtain ⟨p,hp⟩ := h.facets 0
  exact Atlas.bound d (x.rim_bound h) ⟨p,hp.1⟩

end
end NetSpace.Triangle.Input
