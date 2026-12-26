module

public import ConvexUnfolding.Nets.TheoremT.ExteriorReach
public import ConvexUnfolding.Nets.Unfoldings.SourceRecordEdges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every retained exterior index is the same actual checker edge
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open ConvexUnfolding.BinaryTarget ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

theorem exterior_index_bounds (z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false) :
    (I0 z).1<(I0 z).2 ∧ (I0 z).2<1797 := by
  obtain ⟨_,_,hr⟩ := inc_spec z hz
  rcases hr with ⟨h,_⟩|⟨_,hfg,hg,_⟩
  · rw [hnp] at h
    contradiction
  · exact ⟨hfg,hg⟩

theorem actual_exterior_bit (N : Nat) (mask e : W)
    (he : extPart 2697 (extPos N) mask=e) (z : Nat) (hz : z<2697) (hb : bit e z=true) :
    mask.getD (extPos N z) false=true := by
  rw [← he] at hb
  unfold extPart at hb
  rw [bit_ofFn _ _ hz] at hb
  exact hb

theorem exterior_record_edge (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false) :
    let p := extPos (srcN x) z
    p<(Labels.mesh x).edges.length ∧
      Fib.RT.edgeEnds (Labels.labelOfData (Labels.data x)) (Labels.mesh x) p=shiftPair (srcN x) (E0 z) ∧
      ((sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face0=
          exteriorTreeFace x mask (I0 z).1 ∧
        sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face1=
          exteriorTreeFace x mask (I0 z).2) ∨
       (sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face0=
          exteriorTreeFace x mask (I0 z).2 ∧
        sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face1=
          exteriorTreeFace x mask (I0 z).1)) := by
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have heq := incid_full_nonport (srcN x) z hz hnp
  rw [extEdges_getD _ _ hz] at heq
  have hf : (I0 z).1+(2*srcN x+1)<nFaces (srcN x) := by unfold nFaces; omega
  have hg' : (I0 z).2+(2*srcN x+1)<nFaces (srcN x) := by unfold nFaces; omega
  have hne : (I0 z).1+(2*srcN x+1)≠(I0 z).2+(2*srcN x+1) := by omega
  have hab : (shiftPair (srcN x) (E0 z)).1<(shiftPair (srcN x) (E0 z)).2 := X1H.lab_lt _ z hz
  have hfe : hasEdge (CanB.FF (srcN x) ((I0 z).1+(2*srcN x+1))) (shiftPair (srcN x) (E0 z))=true := by
    apply incid_mem
    rw [heq]
    exact List.mem_cons_self
  have hge : hasEdge (CanB.FF (srcN x) ((I0 z).2+(2*srcN x+1))) (shiftPair (srcN x) (E0 z))=true := by
    apply incid_mem
    rw [heq]
    exact List.mem_cons_of_mem _ (List.mem_cons_self)
  obtain ⟨p,hp,hl,hfaces⟩ := full_faces_edge x src hx _ _ hf hg' hne _ hab hfe hge
  have hplt : p<(fullLabels (srcN x)).length := by
    rw [← Labels.edge_labels x src hx,← PropW.BodyView.edges_length (Labels.data x) (Labels.mesh x)
      (Labels.mesh_from_data x src hx)]
    exact hp
  have hpos : extPos (srcN x) z=p := by
    unfold extPos
    rw [extEdges_getD _ _ hz,← hl,getD_lt _ hplt]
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

#print axioms exterior_record_edge
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
