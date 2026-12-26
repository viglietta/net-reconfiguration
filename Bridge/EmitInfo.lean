import Bridge.EmitPermute
import Bridge.EmitTable

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding MaskAdapter
open SectionG.EdgeLabelSort (edgeVal)
variable {n : Nat} {d : BinaryTarget.Data} {M : Mesh} {bits : Word}

def physical (mesh : Word → Word) (z : Word) := edgeWords (mesh z)
def info (mesh : Word → Word) := reorder tableKeys tableTags (physical mesh)
def emit (mesh : Word → Word) := assemble mesh (info mesh)

theorem physical_poly {mesh : Word → Word} (hm : PolyTime mesh) : PolyTime (physical mesh) :=
  polyTime_comp (f:=mesh) (g:=edgeWords) edgeWords_poly hm

theorem info_poly {mesh : Word → Word} (hm : PolyTime mesh) : PolyTime (info mesh) :=
  reorder_poly tableKeys_poly tableTags_poly (physical_poly hm)

theorem emit_poly {mesh : Word → Word} (hm : PolyTime mesh) : PolyTime (emit mesh) :=
  assemble_poly hm (info_poly hm)

theorem info_spec (mesh : Word → Word) (I : Instance n)
    (p : RegisteredPatch.Body d M (Sequence.flags I.problem) id)
    (hm : mesh (NCLWord.encode I) = bits) (parsed : BinaryTarget.parse bits = some d) :
    info mesh (NCLWord.encode I) =
      tags I (Assembled.generated I p.join (ExteriorRoute.outside p.join)) := by
  obtain ⟨ks,hk,hkv⟩ := tableKeys_spec I
  obtain ⟨ws,hw,hwv⟩ := edgeWords_spec parsed
  have e : physical mesh (NCLWord.encode I) = SectionF.RegisteredListFold.encodeList ws := by
    rw [physical,hm,hw]
  refine reorder_spec hk (tableTags_spec I) e ?_ ?_ ?_
  · rw [hwv]
    exact EmitAligned.edge_nodup d
  · rw [←List.length_map (f:=edgeVal) (as:=ws),hwv,EmitAligned.edge_length I p,
      List.length_map,List.length_ofFn]
  · rw [hwv,hkv]
    exact EmitAligned.aligned I p

theorem emit_spec (mesh : Word → Word) (I : Instance n)
    (p : RegisteredPatch.Body d M (Sequence.flags I.problem) id)
    (hm : mesh (NCLWord.encode I) = bits) (parsed : BinaryTarget.parse bits = some d) :
    emit mesh (NCLWord.encode I) =
      Installed.pair I bits (Assembled.generated I p.join (ExteriorRoute.outside p.join)) := by
  have h : BinaryTarget.parseMesh bits = some M := by
    simp [BinaryTarget.parseMesh,parsed,p.mesh]
  exact assemble_spec mesh (info mesh) I bits _ hm (info_spec mesh I p hm parsed)
    (BinaryTarget.parseMesh_edge_bound _ _ h)

end Bridge.Emit
