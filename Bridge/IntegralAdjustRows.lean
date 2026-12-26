import Bridge.EmitAligned

namespace Bridge.Integral.Align
open ConvexUnfolding MaskAdapter BinaryTarget SingleCut
open RegisteredPatch HullRows ExteriorFrame
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (E0)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

variable {n : Nat} (I : Instance n)
variable {d : Data} {M : Mesh} {ρ : Nat → Nat} (p : Body d M (Sequence.flags I.problem) ρ)
variable (encode : RowSchedule.Entry I.problem → Complexity.Word)
variable (outside : ∀ t, encode (.outside t) = [false,!t])

def tags :=
  (RowSchedule.rows I.problem).map encode ++
    (List.range 2697).map (fun i => [false,SectionI.CanB.e0.getD i false])

private abbrev rows := (Assembled.generated I p.join (ExteriorRoute.outside p.join)).row

private def record (k : Nat) :=
  ((edgeLabels (faceLabels d)).getD k (0,0),
    ((List.ofFn (rows I p)).map encode).getD k [])

private theorem ordered_list :
    (edgeLabels (faceLabels d)).zip ((List.ofFn (rows I p)).map encode) =
      (List.range M.edges.length).map (record I p encode) := by
  apply List.ext_getElem (by simp [EmitAligned.edge_length I p])
  intro i _ hi
  have hi' : i < M.edges.length := by simpa using hi
  have a : i < (edgeLabels (faceLabels d)).length := (EmitAligned.edge_length I p).symm ▸ hi'
  have b : i < ((List.ofFn (rows I p)).map encode).length := by simpa using hi'
  rw [List.getElem_zip,List.getElem_map (record I p encode),List.getElem_range,record,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem a,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b]
  rfl

private theorem rec_entry {e : EdgeLabel} (he : e ∈ edgeLabels (faceLabels d)) :
    record I p encode (index d e) =
      (e,encode (rows I p ⟨index d e,index_bound p.mesh he⟩)) := by
  have hk := index_bound p.mesh he
  have a : index d e < (edgeLabels (faceLabels d)).length := List.idxOf_lt_length_of_mem he
  have b : index d e < ((List.ofFn (rows I p)).map encode).length := by simpa using hk
  unfold record
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem a,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b]
  simp only [Option.getD_some,List.getElem_map,List.getElem_ofFn]
  exact Prod.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem he)) rfl

private theorem internal (r : RowSchedule.Entry I.problem) (hr : r ∈ RowSchedule.rows I.problem) :
    let e := RowSchedule.key I.problem r
    record I p encode (addr d ρ e) = (side ρ e,encode r) := by
  let e := RowSchedule.key I.problem r
  have he : e ∈ InsertedEdges.edges (Sequence.flags I.problem) := by
    rw [← RowSchedule.keys]
    exact List.mem_map_of_mem hr
  have label := (p.marked he).2
  change record I p encode (index d (side ρ e)) = _
  rw [rec_entry I p encode label]
  let k : Fin M.edges.length := ⟨addr d ρ e,index_bound p.mesh label⟩
  have mem : k.val ∈ (frame p.join).patch.edges := List.mem_map_of_mem he
  obtain ⟨good,found⟩ := RowsFromFrame.internal I.problem (frame p.join)
    (ExteriorRoute.outside p.join) rfl (e := k) mem
  have eq : FlagEdges.endpoints (frame p.join) k.val = e := by
    change FlagEdges.sorted (RegisteredPatch.endpoints d _ ρ (addr d ρ e)).1
      (RegisteredPatch.endpoints d _ ρ (addr d ρ e)).2 = _
    rw [p.lookup he]
    exact FlagEdges.sorted_eq (p.marked he).1
  exact congrArg (fun q => (side ρ e,encode q))
    (map_inj (RowSchedule.unique_keys I.problem) good hr (found.trans eq))

include outside in
private theorem external (i : Nat) (hi : i < 2697) :
    record I p encode (extEdge d (Sequence.flags I.problem) ρ i) =
      (side (fixed (Sequence.flags I.problem) ρ) (E0 i),[false,SectionI.CanB.e0.getD i false]) := by
  have label := p.ext_mem hi
  unfold extEdge addr
  rw [rec_entry I p encode label]
  let k : Fin M.edges.length := ⟨p.join.edge i,index_bound p.mesh label⟩
  have eq : rows I p k = .outside (ExteriorRoute.outside p.join k) :=
    RowsFromFrame.exterior _ _ _ (p.disjoint i hi)
  have bit := ExteriorRoute.read p.join SectionI.CanB.e0 i hi
  change (hinges _).getD k.val false = _ at bit
  rw [List.getD_eq_getElem?_getD,hingeAt] at bit
  change (_, encode (rows I p k)) = _
  rw [eq,outside]
  exact congrArg (fun t => (side (fixed (Sequence.flags I.problem) ρ) (E0 i),[false,t])) bit

include outside in
theorem aligned :
    ((edgeLabels (faceLabels d)).zip ((List.ofFn
      (Assembled.generated I p.join (ExteriorRoute.outside p.join)).row).map encode)).Perm
      ((EmitAligned.keys I ρ).zip (tags I encode)) := by
  rw [ordered_list I p encode]
  apply (p.partition.symm.map (record I p encode)).trans
  change (((InsertedEdges.edges _).map (addr d ρ) ++ (List.range 2697).map
    (extEdge d (Sequence.flags I.problem) ρ)).map _).Perm _
  simp only [EmitAligned.keys,tags,← RowSchedule.keys,List.map_append,List.map_map]
  rw [List.zip_append (by simp),List.zip_map',List.zip_map']
  apply List.Perm.append <;> apply List.Perm.of_eq <;> apply List.map_congr_left
  · exact internal I p encode
  · exact fun i hi => external I p encode outside i (List.mem_range.mp hi)

end
end Bridge.Integral.Align
