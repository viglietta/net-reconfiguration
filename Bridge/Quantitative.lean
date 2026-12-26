import Bridge.Refinements
import Bridge.Detour
import Bridge.SizeGraph

namespace Bridge.Detour
open SingleCut Complexity ConvexUnfolding Leaf
open Emit.Fixed (word)
noncomputable section
set_option maxRecDepth 18000

theorem measured {n : Nat} (hn : 0 < n) :
    ∃ (k : Nat) (mesh : Word) (D : BinaryTarget.Data) (a z : Masks.Mask k),
      Integral.Adjust.compile (word (family hn)) = Binary.instanceWord mesh a z ∧
      Integral.IntegerMesh mesh ∧ Metric.Adjust.Two a z ∧ Metric.Adjust.Two z a ∧
      D.faces.length ≤ 62110 + 156*n + 72*(n*(26*n+7)) ∧
      Exact mesh D a z (fun b => (24*n+18)*2^n + 28 ≤ b) := by
  obtain ⟨k,mesh,D,a,z,w,grid,left,right,proof⟩ := printed hn
  refine ⟨k,mesh,D,a,z,w,grid,left,right,?_,proof⟩
  rw [SizeGraph.printed_count (family hn) w proof.parsed]
  have h := SizeGraph.count_bound (family hn).2
  obtain ⟨bits,length⟩ := family_size hn
  omega

end
end Bridge.Detour
