module

public import ConvexUnfolding.Nets.Unfoldings.SourceFanLabels
public import ConvexUnfolding.Nets.Unfoldings.RouteHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual checker indices for each retained source hinge
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development

open ConvexUnfolding.BinaryTarget ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
  ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchLabels

noncomputable section

theorem full_faces_edge (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (f g : Nat) (hf : f<Ext.nFaces (srcN x)) (hg : g<Ext.nFaces (srcN x)) (hfg : f≠g)
    (e : Nat × Nat) (he : e.1<e.2)
    (hfe : hasEdge (CanB.FF (srcN x) f) e=true)
    (hge : hasEdge (CanB.FF (srcN x) g) e=true) :
    ∃ p, p<(Labels.mesh x).edges.length ∧ (fullLabels (srcN x)).getD p (0,0)=e ∧
      (((edgeAt (Labels.mesh x) p).face0=Ext.actIdx (srcN x) f ∧
        (edgeAt (Labels.mesh x) p).face1=Ext.actIdx (srcN x) g) ∨
       ((edgeAt (Labels.mesh x) p).face0=Ext.actIdx (srcN x) g ∧
        (edgeAt (Labels.mesh x) p).face1=Ext.actIdx (srcN x) f)) := by
  have hm := Labels.mesh_from_data x src hx
  obtain ⟨hlen,hinj,_,hget⟩ := PropW.BodyView.body_faces Ext.coeffHeight x src hx (Labels.mesh x) hm
  have cont : ∀ h, h<Ext.nFaces (srcN x) → hasEdge (CanB.FF (srcN x) h) e=true →
      containsVertex ((faceLabels (Labels.data x)).getD (Ext.actIdx (srcN x) h) ⟨0,0,0⟩) e.1=true ∧
      containsVertex ((faceLabels (Labels.data x)).getD (Ext.actIdx (srcN x) h) ⟨0,0,0⟩) e.2=true := by
    intro h hh hhe
    rw [hget h hh,PropW.BodyView.contains_toFL,PropW.BodyView.contains_toFL]
    exact (CanB.hasEdge_iff_corners _ _ he).mp hhe
  obtain ⟨p,hp,hl,hfaces⟩ := Labels.edge_of_two_faces (Labels.data x) (Labels.mesh x) hm e he
    (Ext.actIdx (srcN x) f) (Ext.actIdx (srcN x) g)
    (by rw [hlen]; exact PropW.BodyView.actIdx_lt _ _ hf)
    (by rw [hlen]; exact PropW.BodyView.actIdx_lt _ _ hg)
    (fun h => hfg (hinj f g hf hg h)) (cont f hf hfe) (cont g hg hge)
  exact ⟨p,hp,by rw [← Labels.edge_labels x src hx]; exact hl,hfaces⟩

/-- The source position is precisely the physical mesh-edge index, with its
two reference source-face indices and both endpoint labels retained. -/
theorem source_record_edge (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (i k : Nat) (hi : i<srcN x) (hk : k<3) :
    let p := srcPos (srcN x) (3*i+k)
    p<(Labels.mesh x).edges.length ∧
      Fib.RT.edgeEnds (Labels.labelOfData (Labels.data x)) (Labels.mesh x) p=srcEdge (3*i+k) ∧
      ((sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face0=
          Labels.faceInTree x mask (patchEnds (srcN x) i k).1 ∧
        sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face1=
          Labels.faceInTree x mask (patchEnds (srcN x) i k).2) ∨
       (sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face0=
          Labels.faceInTree x mask (patchEnds (srcN x) i k).2 ∧
        sourceToOrder (traversal (Labels.mesh x) mask) (edgeAt (Labels.mesh x) p).face1=
          Labels.faceInTree x mask (patchEnds (srcN x) i k).1)) := by
  obtain ⟨hne,hf,hg,_⟩ := label_incidence (srcN x) i k hi hk
  have hff : (patchEnds (srcN x) i k).1<Ext.nFaces (srcN x) := by unfold Ext.nFaces; omega
  have hgf : (patchEnds (srcN x) i k).2<Ext.nFaces (srcN x) := by unfold Ext.nFaces; omega
  obtain ⟨p,hp,hl,hfaces⟩ := full_faces_edge x src hx _ _ hff hgf hne _ (CanB.srcEdge_lt _)
    ((CanB.incid_src _ i k hi hk _ hff).mpr (Or.inl rfl))
    ((CanB.incid_src _ i k hi hk _ hgf).mpr (Or.inr rfl))
  have hplt : p<(fullLabels (srcN x)).length := by
    rw [← Labels.edge_labels x src hx,← PropW.BodyView.edges_length (Labels.data x) (Labels.mesh x)
      (Labels.mesh_from_data x src hx)]
    exact hp
  have hpos : srcPos (srcN x) (3*i+k)=p := by
    unfold srcPos
    rw [← hl,getD_lt _ hplt]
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

#print axioms source_record_edge
end
end ConvexUnfolding.SectionJ.Development
