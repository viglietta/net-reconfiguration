import HardGeometry
import ConvexUnfolding.Input.GeometricDataValidity

namespace NetSpace.Triangle
open Bridge SingleCut Complexity ConvexUnfolding BinaryTarget RationalArea
open HullEdgeIncidence GeometricDataValidity HullValidationConverse SimplicialFaces
open SectionI Val

set_option maxRecDepth 18000
set_option maxHeartbeats 1100000

namespace Input

def labels (x : Input) := edgeLabels (faceLabels x.data)

def label (x : Input) (i : Fin x.mesh.edges.length) := x.labels.getD i.val (0,0)

theorem geometry (x : Input) : GeometricData (K := ℝ) x.data :=
  (meshFromData_nonempty_iff_geometry x.data).mp ⟨x.mesh,x.good⟩

theorem labels_length (x : Input) : x.labels.length = x.mesh.edges.length :=
  (mapPartial_length _ _ _ (meshFromData_decomposition _ _ x.good).2.2.1).symm

theorem label_at (x : Input) (i : Fin x.mesh.edges.length) :
    x.labels[i.val]? = some (x.label i) := by
  have h : i.val < x.labels.length := by rw [x.labels_length]; exact i.isLt
  simp [label,List.getD,h]

theorem label_bounds (x : Input) (i : Fin x.mesh.edges.length) :
    (x.label i).1 < (x.label i).2 ∧ (x.label i).2 < (points x.data).length :=
  edgeLabels_bounds _ _ (meshFromData_decomposition _ _ x.good).1 _ (List.mem_of_getElem? (x.label_at i))

theorem label_incidence (x : Input) (v : Nat) (i : Fin x.mesh.edges.length) :
    Pivot.actual x.data v i ↔ (x.label i).1 = v ∨ (x.label i).2 = v := Iff.rfl

theorem indexed_edge (x : Input) (i : Fin x.mesh.edges.length) :
    makeEdge (faceLabels x.data) (x.label i) = some (x.mesh.edges[i.val]) := by
  have h : i.val < x.labels.length := by rw [x.labels_length]; exact i.isLt
  have t := mapPartial_index _ _ _ (0,0) x.mesh.edges[i.val]
    (meshFromData_decomposition _ _ x.good).2.2.1 i.val h
  rwa [← List.getElem_eq_getD (h:=i.isLt)] at t

theorem exact_incidence (x : Input) (i : Fin x.mesh.edges.length) :
    incident (faceLabels x.data) (x.label i) =
      [x.mesh.edges[i.val].face0,x.mesh.edges[i.val].face1] :=
  (makeEdge_exact _ _ _ (x.indexed_edge i)).1

theorem labels_order (x : Input) :
    x.labels.Nodup ∧ x.labels.Pairwise (fun e f => e.1 < f.1 ∨ (e.1 = f.1 ∧ e.2 ≤ f.2)) :=
  ⟨edgeLabels_nodup _,edgeLabels_sorted _⟩

theorem represent (xs : List Q3) (h : SimplicialHull (K := ℝ) xs)
    (q : ∀ f, GeometricFacet (K := ℝ) xs f → ∃ t : Rat,
      0 < t ∧ t*t = tri (pointAt xs f.a) (pointAt xs f.b) (pointAt xs f.c))
    (a b : EdgeLabel → Bool) :
    ∃ x : Input, points x.data = xs ∧
      (∀ i, x.a i = a (x.label i)) ∧ (∀ i, x.b i = b (x.label i)) := by
  classical
  let fs := (candidates xs.length).filter (supporting xs)
  have scan : hullFacets xs = some fs := hullFacets_of_simplicialHull _ h
  have areas (f : FacetLabel) : ∃ t : Rat, f ∈ fs →
      0 < t ∧ t*t = tri (pointAt xs f.a) (pointAt xs f.b) (pointAt xs f.c) := by
    by_cases mem : f ∈ fs
    · obtain ⟨z,hz⟩ := q f ((mem_iff_geometricFacet xs fs scan f).mp mem)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨0,fun hf => (mem hf).elim⟩
  choose area ok using areas
  let body : Interface.PhysicalBody := ⟨xs,fs.map fun f => (f,area f)⟩
  have positions : points body.data = xs := points_data body
  have labels : faceLabels body.data = fs := by
    rw [faceLabels_data]
    simp [body,Function.comp_def]
  have input : MeshValidationComplete.InputAreas body.data := by
    intro fc mem
    change fc ∈ ((fs.map fun f => (f,area f)).map
      fun p => (⟨p.1.a,p.1.b,p.1.c,Interface.ratCode p.2⟩ : FaceCode)) at mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
    obtain ⟨pos,sq⟩ := ok f hf
    rw [positions,ratCode_value]
    exact ⟨pos,by grind,sq⟩
  have hull : hullFacets (points body.data) = some (faceLabels body.data) := by
    rw [positions,labels]; exact scan
  obtain ⟨M,good⟩ := MeshValidationComplete.meshFromData_exists_of_hull_and_areas body.data hull input
  let edge (i : Fin M.edges.length) := (edgeLabels (faceLabels body.data)).getD i.val (0,0)
  exact ⟨⟨Reg.encodeData body.data,body.data,M,Reg.parse_physicalBody body,good,
    a ∘ edge,b ∘ edge⟩,positions,fun _ => rfl,fun _ => rfl⟩

end Input
end NetSpace.Triangle
