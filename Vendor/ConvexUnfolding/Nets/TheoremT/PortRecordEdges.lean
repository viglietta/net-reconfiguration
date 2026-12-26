module

public import ConvexUnfolding.Nets.TheoremT.PortGeometry
public import ConvexUnfolding.Nets.TheoremT.ExteriorOrders
public import ConvexUnfolding.Nets.Unfoldings.SourceRecordEdges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The three port labels are actual checker edges
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.BinaryTarget ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchLabels
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

noncomputable section

theorem port_record_edge (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (i : Nat) (hi : i<3) :
    let p := extPos (srcN x) (portIdx i)
    p<(Labels.mesh x).edges.length ∧
      Fib.RT.edgeEnds (Labels.labelOfData (Labels.data x)) (Labels.mesh x) p=portEdge i ∧
      ((sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face0=
          Labels.faceInTree x mask (portFace (srcN x) i) ∧
        sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face1=
          exteriorTreeFace x mask (bridgeFace i)) ∨
       (sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face0=
          exteriorTreeFace x mask (bridgeFace i) ∧
        sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face1=
          Labels.faceInTree x mask (portFace (srcN x) i))) := by
  have hN := Val.srcN_pos x src hx
  have hs := (source_port_labels (srcN x) hN i hi).1
  have heq := incid_full_port (srcN x) i hN hi
  have hup : bridgeFace i<561 := port_faces_upper i hi
  have hf : portFace (srcN x) i<nFaces (srcN x) := by unfold nFaces; omega
  have hg : bridgeFace i+(2*srcN x+1)<nFaces (srcN x) := by unfold nFaces; omega
  have hfg : portFace (srcN x) i≠bridgeFace i+(2*srcN x+1) := by omega
  have hab : (portEdge i).1<(portEdge i).2 := by unfold portEdge; split <;> (try split) <;> decide
  have hfe : hasEdge (CanB.FF (srcN x) (portFace (srcN x) i)) (portEdge i)=true := by
    apply incid_mem
    rw [heq]
    exact List.mem_cons_self
  have hge : hasEdge (CanB.FF (srcN x) (bridgeFace i+(2*srcN x+1))) (portEdge i)=true := by
    apply incid_mem
    rw [heq]
    exact List.mem_cons_of_mem _ (List.mem_cons_self)
  obtain ⟨p,hp,hl,hfaces⟩ := full_faces_edge x src hx _ _ hf hg hfg _ hab hfe hge
  have hplt : p<(fullLabels (srcN x)).length := by
    rw [← Labels.edge_labels x src hx,← PropW.BodyView.edges_length (Labels.data x) (Labels.mesh x)
      (Labels.mesh_from_data x src hx)]
    exact hp
  have hpos : extPos (srcN x) (portIdx i)=p := by
    unfold extPos
    rw [extEdges_getD _ _ (E0_port i hi).2,(E0_port i hi).1,portEdge_shift,← hl,getD_lt _ hplt]
    exact List.Nodup.idxOf_getElem (Fib.MC.fullLabels_nodup _) p hplt
  dsimp only
  rw [hpos]
  refine ⟨hp,?_,?_⟩
  · rw [Labels.edge_ends_label _ _ (Labels.mesh_from_data x src hx) p hp,
      Labels.edge_labels x src hx]
    exact hl
  · rcases hfaces with ⟨h0,h1⟩|⟨h0,h1⟩
    · exact Or.inl ⟨congrArg _ h0,congrArg _ h1⟩
    · exact Or.inr ⟨congrArg _ h0,congrArg _ h1⟩

#print axioms port_record_edge
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
