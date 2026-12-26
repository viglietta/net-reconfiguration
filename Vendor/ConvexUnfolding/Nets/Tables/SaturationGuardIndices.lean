module

public import ConvexUnfolding.Nets.Exterior.PyBlueprintData
public import ConvexUnfolding.Nets.Guards.GuardForest
public import ConvexUnfolding.Nets.Canonical.BodyLayout

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Guard face triples and their literal decoder indices
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation

open ConvexUnfolding.SectionC ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.ExteriorTest.PyBlueprintData

def localGuard (j : Nat) : List Nat := pyGuardFaces.getD j []
def externalFace (N f : Nat) : Nat × Nat × Nat := (extFaces N).getD f (0,0,0)

theorem exterior_face_count (N : Nat) : (extFaces N).length=1797 := by
  simp only [extFaces,List.length_map,lengths_ok.2.2.1]

set_option maxRecDepth 8192 in
theorem guard_slices_checked : ∀ j : Fin 13,
    localGuard j.val=List.range' (guardOff j.val) 137 ∧ guardOff j.val+137≤1797 := by
  decide +kernel

theorem localGuard_bound (j : Nat) (hj : j<13) (f : Nat) (hf : f∈localGuard j) : f<1797 := by
  obtain ⟨h1,h2⟩ := guard_slices_checked ⟨j,hj⟩
  change localGuard j=List.range' (guardOff j) 137 at h1
  change guardOff j+137≤1797 at h2
  rw [h1,List.mem_range'_1] at hf
  omega

theorem guard_faces_as_indices (N j : Nat) (hj : j<13) :
    guardFaces N j=(localGuard j).map (externalFace N) := by
  obtain ⟨h1,h2⟩ := guard_slices_checked ⟨j,hj⟩
  change localGuard j=List.range' (guardOff j) 137 at h1
  change guardOff j+137≤1797 at h2
  rw [h1]
  unfold guardFaces
  have hl := exterior_face_count N
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,List.length_map,List.length_range',hl]
    omega
  · intro i hi _
    have hb : guardOff j+i<(extFaces N).length := by
      simp only [List.length_take,List.length_drop] at hi
      omega
    simp only [List.getElem_take,List.getElem_drop,List.getElem_map,List.getElem_range',Nat.one_mul,
      externalFace,getD_lt _ hb]

#print axioms guard_slices_checked
#print axioms guard_faces_as_indices
end ConvexUnfolding.SectionK.Saturation
