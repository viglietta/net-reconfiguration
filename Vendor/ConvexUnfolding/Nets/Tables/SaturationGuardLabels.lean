module

public import ConvexUnfolding.Nets.Tables.SaturationGuardIndices
public import ConvexUnfolding.Nets.Validation.DistinctFaces

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Recovery of the unique exterior index of a guard face
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation

open ConvexUnfolding.SectionC ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.ExteriorTest.PyBlueprintData

theorem external_faces_nodup (N : Nat) : (extFaces N).Nodup := by
  have h0 : extFaces0.Nodup := Val.nodup_of_map Con.sortLabel _ Val.base_nodup
  apply List.pairwise_map.mpr
  apply h0.imp
  intro a b hne he
  apply hne
  obtain ⟨a0,a1,a2⟩ := a
  obtain ⟨b0,b1,b2⟩ := b
  simpa only [HistoryPlan.mapLabels,Prod.mk.injEq,sh_eq] using he

theorem external_face_index (N f : Nat) (hf : f<1797) :
    (extFaces N).idxOf (externalFace N f)=f := by
  have hl : f<(extFaces N).length := by rw [exterior_face_count]; exact hf
  rw [externalFace,getD_lt _ hl]
  exact (external_faces_nodup N).idxOf_getElem f hl

theorem guard_face_index (N j : Nat) (hj : j<13) (t : Nat × Nat × Nat) (ht : t∈guardFaces N j) :
    t∈extFaces N ∧ (extFaces N).idxOf t∈localGuard j := by
  rw [guard_faces_as_indices N j hj] at ht
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
  have hlt := localGuard_bound j hj f hf
  have hl : f<(extFaces N).length := by rwa [exterior_face_count]
  refine ⟨?_,?_⟩
  · rw [externalFace,getD_lt _ hl]
    exact List.getElem_mem hl
  · rw [external_face_index N f hlt]
    exact hf

#print axioms guard_face_index
end ConvexUnfolding.SectionK.Saturation
