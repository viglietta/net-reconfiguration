import Bridge.SizeCompact

namespace Bridge.SizeGraph
open SingleCut Complexity ConvexUnfolding NCLGraph Leaf
open Emit.Fixed (word standard drawing)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 650000

private theorem mesh_eq {k m : Nat} {u v : Word}
    {a z : Masks.Mask k} {x y : Masks.Mask m}
    (p : Binary.instanceWord u a z = Binary.instanceWord v x y) : u = v := by
  have e := congrArg Binary.unpack p
  rw [Binary.instanceWord,Binary.instanceWord,Binary.unpack_encode,Binary.unpack_encode] at e
  exact congrArg Prod.fst (Option.some.inj e)

theorem labels {n : Nat} {I : Instance n} {bits : Word} (d : Assembled.Data I bits) :
    d.raw.faces.length = 2 * Padded.count I.problem + 1798 := by
  have h := d.body.labels.length_eq
  simp only [RegisteredPatch.allLabels,BinaryTarget.faceLabels,List.length_append,List.length_map,
    List.length_range,ColumnFaces.count,ColumnFaces.number,Sequence.flags_count] at h
  exact h

theorem printed_count (i : NCLWord.Input) {k : Nat} {bits : Word}
    {D : BinaryTarget.Data} {a z : Masks.Mask k}
    (w : Integral.Adjust.compile (word i) = Binary.instanceWord bits a z)
    (r : BinaryTarget.parse bits = some D) :
    D.faces.length = 2 * Padded.count i.2.problem + 1798 := by
  obtain ⟨d⟩ := standard.compiled_data i (drawing i)
  have p := (Integral.Adjust.compile_spec i d).trans (Metric.Adjust.pair_eq i.2 d _)
  have key := mesh_eq (w.symm.trans p)
  rw [key] at r
  have h := congrArg List.length ((Integral.mesh_transfer i).labels _ _ d.read r)
  simp only [BinaryTarget.faceLabels,List.length_map] at h
  exact h.symm.trans (labels d)

theorem graph_distance_size (G : Graph) :
    ∃ (k : Nat) (mesh : Word) (D : BinaryTarget.Data) (a z : Masks.Mask k),
      Integral.Adjust.compile (word (paddedGraph G)) = Binary.instanceWord mesh a z ∧
      Integral.IntegerMesh mesh ∧ Metric.Adjust.Two a z ∧ Metric.Adjust.Two z a ∧
      D.faces.length = 2 * Padded.count (paddedGraph G).2.problem + 1798 ∧
      D.faces.length ≤ max 5038 (1948 + 144*G.edges) ∧
      Exact mesh D a z (fun b =>
        ∃ y l, Path G.move G.I.start y l ∧
          y G.I.marked ≠ G.I.start G.I.marked ∧ 20*l + 28 ≤ b) := by
  obtain ⟨k,mesh,D,a,z,w,grid,left,right,proof⟩ := graph_distance G
  have len := printed_count (paddedGraph G) w proof.parsed
  refine ⟨k,mesh,D,a,z,w,grid,left,right,len,?_,proof⟩
  rw [len,Padded.count,Dimension.N,Dimension.D_eq,← Nat.mul_assoc]
  exact compact_graph G

end
end Bridge.SizeGraph
