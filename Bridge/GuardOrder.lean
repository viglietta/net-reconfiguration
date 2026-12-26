import Bridge.FixedBody
import Bridge.HullTriangles
import ConvexUnfolding.Nets.Labels.FacetOrders
import ConvexUnfolding.Nets.Tables.H1LocalFrame

namespace Bridge.GuardOrder
open ConvexUnfolding MaskAdapter MaskPermutation
open SectionI.H1Cert SectionI.Fib SectionJ.Registered SectionK.Saturation
open SectionH.CountingExterior.ExteriorMesh
open SectionI
open SectionC.FixedGuardData (guardVertex)
open SectionC.FixedGuardConstruction (sourceShift)
open BinaryTarget (Data faceLabels)
open Disk RegisteredPatch HullLabels
open DiskPhysical (copy limits inner)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 700000

def label (d : Data) (i : Nat) (k : Fin 3) :=
  Strong.BodyFacets.labAt ((faceLabels d).getD i ⟨0,0,0⟩) k

theorem offset : ∀ w ∈ guardWindows, w.1 = guardOff (guardWindows.idxOf w) := by
  decide +kernel

def vertex (w : Nat × Nat) (i : Nat) (k : Fin 3) :=
  guardVertex (guardSpec (guardWindows.idxOf w)) (slot i k)

theorem below (w : Nat × Nat) (hw : w ∈ guardWindows)
    (i : Nat) (hi : i < templateFaces.length) (k : Fin 3) : vertex w i k < 901 :=
  h1_guard_vertex_lt _ _ (List.idxOf_lt_length_of_mem hw)
    (template_good.1 _ _ (LocalView.guard_mem _ hi) (slot_mem i k))

private theorem unshift (i : Nat) : externalFace 0 i = F0 i := by
  have eq : SectionC.HistoryPlan.mapLabels (sh 0) = id := by
    funext t
    simp [SectionC.HistoryPlan.mapLabels,sh,sourceShift]
  rw [externalFace,extFaces,eq,List.map_id,F0]

theorem original (w : Nat × Nat) (hw : w ∈ guardWindows)
    (i : Nat) (hi : i < templateFaces.length) (k : Fin 3) :
    SectionJ.Labels.labelAt (F0 (w.1+i)) ((h1MeshOrder (guardWindows.idxOf w)).index k) =
      vertex w i k := by
  have hj : guardWindows.idxOf w < 13 := List.idxOf_lt_length_of_mem hw
  rw [offset w hw,← unshift,h1_mesh_corner 0 _ _ hj hi]
  simp [guardLabel,vertex,slot,sh,sourceShift]

variable {d : Data} {M : Mesh} {flags : List Bool}
  (p : Body d M flags id) (a : ExteriorRoute.Attach p.join)
  (w : Nat × Nat) (hw : w ∈ guardWindows)

include p in
theorem external (i : Nat) (hi : i < 1797) :
    ∃ o : Order, ∀ k : Fin 3, label d (p.join.face i) (o.index k) =
      shift flags (SectionJ.Labels.labelAt (F0 i) k) := by
  have bound := List.idxOf_lt_length_of_mem (p.external i hi)
  obtain ⟨q,hq⟩ := SectionJ.Labels.sort_order (HullTriangles.ext flags i)
  refine ⟨q.inverse,fun k => ?_⟩
  change label d ((faceLabels d).idxOf (exteriorLabel flags id i)) _ = _
  rw [label,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,List.getElem_idxOf]
  change Strong.BodyFacets.labAt (SectionI.Con.sortLabel (HullTriangles.ext flags i)) _ = _
  rw [hq,inverse_index]
  rcases CP.fin3 k with rfl|rfl|rfl <;> rfl

include p a hw

theorem numbered (i : Nat) (hi : i < templateFaces.length) :
    (copy p.join a w hw).num (LocalView.guardFace i) = p.join.face (w.1+i) := by
  change p.join.face (w.1 + templateFaces.idxOf (DiskPairs.tri i)) = _
  rw [(DiskPairs.pick hi).2]

theorem valid (i : Nat) (hi : i < templateFaces.length) :
    (copy p.join a w hw).num (LocalView.guardFace i) < M.faces.length := by
  rw [numbered p a w hw i hi]
  exact ExteriorRoute.face_bound p.join a _ (Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left hi w.1) (limits w hw))

theorem orders :
    ∃ o : Nat → Order, ∀ i, i < templateFaces.length → ∀ k : Fin 3,
      label d ((copy p.join a w hw).num (LocalView.guardFace i)) ((o i).index k) =
        shift flags (vertex w i k) := by
  have each (i : Nat) : ∃ o : Order, i < templateFaces.length → ∀ k : Fin 3,
      label d ((copy p.join a w hw).num (LocalView.guardFace i)) (o.index k) =
        shift flags (vertex w i k) := by
    by_cases hi : i < templateFaces.length
    · have bound : w.1 + i < 1797 := Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left hi w.1) (limits w hw)
      obtain ⟨q,hq⟩ := external p _ bound
      refine ⟨SectionJ.Labels.composeOrder q (h1MeshOrder (guardWindows.idxOf w)),fun _ k => ?_⟩
      rw [numbered p a w hw i hi,SectionJ.Labels.composeOrder_index,hq,original w hw i hi k]
    · exact ⟨.abc,fun h => (hi h).elim⟩
  exact ⟨fun i => (each i).choose, fun i => (each i).choose_spec⟩

theorem adjacent {h : List Bool} {i j : Nat} (link : Link (copy p.join a w hw) h i j) :
    Adjacent M h ((copy p.join a w hw).num (LocalView.guardFace i))
      ((copy p.join a w hw).num (LocalView.guardFace j)) := by
  obtain ⟨_,_,e,he,pair⟩ := link
  obtain ⟨mem,live⟩ := List.mem_filter.mp he
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
  exact ⟨_,ExteriorRoute.bound p.join _ (inner w hs).1,live,pair.imp id And.symm⟩

end
end Bridge.GuardOrder
