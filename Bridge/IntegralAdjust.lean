import Bridge.IntegralAdjustRows
import Bridge.IntegralAdjustTags
import Bridge.IntegralReduction

namespace Bridge.Integral.Adjust
open ConvexUnfolding Complexity SingleCut Emit
open GateInit SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList)
open SectionG.EdgeLabelSort (edgeVal)
open SectionI.Reg3 (encodeList_append)
open Emit.Fixed (word standard)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

variable {n m : Nat} (I : Instance n)

def table (w : Word) := schedule w ++ encodeList outsideTags
def info := reorder tableKeys table (Emit.physical writeMesh)
def compile := assemble writeMesh info

theorem table_poly : PolyTime table := cat_poly schedule_poly (const_poly _)

theorem info_poly : PolyTime info :=
  reorder_poly tableKeys_poly table_poly (Emit.physical_poly writeMesh_poly)

theorem compile_poly : PolyTime compile :=
  assemble_poly writeMesh_poly info_poly

theorem table_spec :
    table (NCLWord.encode I) = encodeList (Align.tags I question) := by
  rw [table,schedule_spec,←encodeList_append]
  rfl

def tags (a : Installed.Rows I m) := encodeList ((List.ofFn a.row).map question)

theorem info_spec (data : Assembled.Data I (standard.writeMesh (NCLWord.encode I))) :
    info (NCLWord.encode I) = tags I (Assembled.rows I _ data) := by
  obtain ⟨ks,hk,hkv⟩ := tableKeys_spec I
  have trans := mesh_transfer ⟨_,I⟩
  obtain ⟨D,_,parsed,_,_⟩ := trans.grid
  obtain ⟨ws,hw,hwv⟩ := edgeWords_spec parsed
  rw [← trans.labels _ _ data.read parsed] at hwv
  have e : Emit.physical writeMesh (NCLWord.encode I) = encodeList ws := hw
  refine reorder_spec hk (table_spec I) e ?_ ?_ ?_
  · rw [hwv]
    exact EmitAligned.edge_nodup data.raw
  · rw [←List.length_map (f:=edgeVal) (as:=ws),hwv,EmitAligned.edge_length I data.body,
      List.length_map,List.length_ofFn]
  · rw [hwv,hkv]
    exact Align.aligned I data.body question (fun _ => rfl)

theorem bits_spec (t : Bool) (a : Installed.Rows I m) :
    realBits t (pairWords (NCLWord.encode I) (tags I a)) =
      hinges (Metric.Adjust.mask I (Installed.table I a) t) := by
  rw [realBits,tags,concat_spec _ _ _ _ _ (secondWord_pair ..),firstWord_pair,List.flatMap_map]
  have singleton {α : Type} (f : α → Bool) (xs : List α) :
      xs.flatMap (fun x => [f x]) = xs.map f := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.flatMap_cons,ih]; rfl
  simp only [retain_spec,singleton,List.map_ofFn]
  rfl

def pair (bits : Word) (a : Installed.Rows I m) :=
  Binary.instanceWord bits (Metric.Adjust.mask I (Installed.table I a) false)
    (Metric.Adjust.mask I (Installed.table I a) true)

theorem assemble_spec (a : Installed.Rows I m)
    (eq : info (NCLWord.encode I) = tags I a)
    (bound : m ≤ Wire.Width (writeMesh (NCLWord.encode I))) :
    compile (NCLWord.encode I) = pair I (writeMesh (NCLWord.encode I)) a := by
  simp only [compile,assemble,eq,bits_spec I _ a,padded_spec _ _ bound]
  rfl

theorem compile_spec (i : NCLWord.Input)
    (data : Assembled.Data i.2 (standard.writeMesh (word i))) :
    compile (word i) = pair i.2 (writeMesh (word i)) (Assembled.rows i.2 _ data) := by
  obtain ⟨d,_,p⟩ := (mesh_transfer i).scaled
  exact assemble_spec i.2 (Assembled.rows i.2 _ data) (info_spec i.2 data)
    (BinaryTarget.parseMesh_edge_bound _ (Dilate.mesh (d:Rat) data.mesh)
      (p _ (Assembled.parsed _ _ data)))

end
end Bridge.Integral.Adjust
