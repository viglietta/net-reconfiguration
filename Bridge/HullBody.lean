import Bridge.HullCycles
import ConvexUnfolding.Nets.Registered.Encode

namespace Bridge.HullBody
open ConvexUnfolding BinaryTarget SectionI Val RationalArea MaskAdapter
open RegisteredPatch
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

variable (flags : List Bool) (vs : List Q3) (area : FacetLabel → Rat)

def sorted := (allLabels flags id).mergeSort Con.labelLE

def body : Interface.PhysicalBody :=
  ⟨vs,(sorted flags).map fun f => (f,area f)⟩

abbrev data := (body flags vs area).data

def word := Reg.encodeData (data flags vs area)

theorem parsed : BinaryTarget.parse (word flags vs area) = some (data flags vs area) :=
  Reg.parse_physicalBody (body flags vs area)

theorem positions : points (data flags vs area) = vs :=
  points_data (body flags vs area)

theorem labels : faceLabels (data flags vs area) = sorted flags := by
  rw [data,faceLabels_data]
  simp [body,Function.comp_def]

theorem perm : (faceLabels (data flags vs area)).Perm (allLabels flags id) := by
  rw [labels]
  exact List.mergeSort_perm _ _

theorem lex : (sorted flags).Pairwise FacetOrder.Lex := by
  have nd := (List.mergeSort_perm (allLabels flags id) Con.labelLE).symm.nodup
    (HullLabels.distinct flags)
  have le := List.pairwise_mergeSort Con.labelLE_trans Con.labelLE_total (allLabels flags id)
  exact (le.and nd).imp (fun h => lex_of_labelLE _ _ h.1 h.2)

def Supports : Prop := ∀ f ∈ allLabels flags id, StrictTri vs f.a f.b f.c

def Areas : Prop := ∀ f ∈ allLabels flags id, 0 < area f ∧
  area f * area f = tri (pointAt vs f.a) (pointAt vs f.b) (pointAt vs f.c)

structure Geometry : Prop where
  size : vs.length = HullLabels.vertices flags
  strict : Supports flags vs
  area_ok : Areas flags vs area

theorem certificate (size : vs.length = HullLabels.vertices flags) (strict : Supports flags vs) :
    HullCertificate vs (sorted flags) := by
  refine ⟨by rw [size]; unfold HullLabels.vertices; omega,lex flags,?_,?_⟩
  · intro f h
    have mem : f ∈ allLabels flags id := List.mem_mergeSort.mp h
    obtain ⟨a,b,c⟩ := HullLabels.ordered flags f mem
    exact ⟨a,b,by rw [size]; exact c,strict f mem⟩
  · intro v hv
    rw [size] at hv
    obtain ⟨cyc,len,nd,off,around⟩ := HullLinks.cycles flags v hv
    exact ⟨cyc,len,nd,off,fun i hi => List.mem_mergeSort.mpr (around i hi)⟩

theorem input (areas : Areas flags vs area) :
    MeshValidationComplete.InputAreas (data flags vs area) := by
  intro fc h
  change fc ∈ (((sorted flags).map fun f => (f,area f)).map
    fun p => (⟨p.1.a,p.1.b,p.1.c,Interface.ratCode p.2⟩ : FaceCode)) at h
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  obtain ⟨pos,sq⟩ := areas f (List.mem_mergeSort.mp hf)
  rw [positions,ratCode_value]
  exact ⟨pos,by grind,sq⟩

variable {flags vs area}

theorem Geometry.labels_ok (g : Geometry flags vs area) :
    hullFacets (points (data flags vs area)) = some (faceLabels (data flags vs area)) := by
  rw [positions,labels]
  exact hullFacets_of_certificate (certificate flags vs g.size g.strict)

theorem Geometry.accepted (g : Geometry flags vs area) :
    ∃ M, BinaryTarget.parseMesh (word flags vs area) = some M ∧
      RegisteredPatch.Body (data flags vs area) M flags id := by
  have cert : HullCertificate (points (data flags vs area)) (faceLabels (data flags vs area)) := by
    rw [positions,labels]
    exact certificate flags vs g.size g.strict
  obtain ⟨m,mesh⟩ := meshFromData_of_certificate _ cert (input flags vs area g.area_ok)
  refine ⟨m,?_,mesh,fun h => h,perm flags vs area⟩
  rw [BinaryTarget.parseMesh,parsed]
  exact mesh

theorem Geometry.traversable (g : Geometry flags vs area) :
    ∃ M, BinaryTarget.parseMesh (word flags vs area) = some M ∧
      ∃ p : RegisteredPatch.Body (data flags vs area) M flags id,
        RowRoute.Exterior (ExteriorFrame.frame p.join) (ExteriorRoute.outside p.join) := by
  obtain ⟨M,h,p⟩ := g.accepted
  exact ⟨M,h,p,p.exterior⟩

end Bridge.HullBody
