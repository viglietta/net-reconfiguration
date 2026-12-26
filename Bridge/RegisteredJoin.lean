import Bridge.RegisteredPatch
import Bridge.ExteriorFaces

namespace Bridge.RegisteredPatch
open Column ConvexUnfolding MaskAdapter Regions HullRows
open ConvexUnfolding.BinaryTarget (Data faceLabels edgeLabels)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData (extEdgesLit)
open ConvexUnfolding.SectionI
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

def extFace (d : Data) (flags : List Bool) (ρ : Nat → Nat) (i : Nat) :=
  number d (exteriorLabel flags ρ i)

def extEdge (d : Data) (flags : List Bool) (ρ : Nat → Nat) (i : Nat) :=
  addr d (fixed flags ρ) (E0 i)

theorem ordered (i : Nat) (hi : i < 2697) : (E0 i).1 < (E0 i).2 := by
  have mem : E0 i ∈ extEdgesLit := by
    rw [E0_eq,getD_lt _ (by rw [lengths_ok.1]; exact hi)]
    exact List.getElem_mem _
  exact of_decide_eq_true (List.all_eq_true.mp CanB.extLit_strict _ mem)

namespace Body
variable {d : Data} {M : Mesh} {flags : List Bool} {ρ : Nat → Nat}
    (p : Body d M flags ρ)
include p

theorem fixed_inj : Injective (fixed flags ρ) := by
  intro a b eq
  have h := p.inj eq
  split at h <;> split at h <;> omega

theorem external (i : Nat) (hi : i < 1797) : exteriorLabel flags ρ i ∈ faceLabels d :=
  p.labels.symm.subset (List.mem_append.mpr
    (.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)))

theorem separated {f : Triangle} (hf : (build flags).faces f) {i : Nat} (hi : i < 1797) :
    stamp ρ f ≠ exteriorLabel flags ρ i :=
  (List.nodup_append.mp p.distinct).2.2 _ (List.mem_map_of_mem (ColumnFaces.listed hf))
    _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

theorem outer_inj {i j : Nat} (hi : i < 1797) (hj : j < 1797)
    (eq : exteriorLabel flags ρ i = exteriorLabel flags ρ j) : i = j :=
  map_inj (List.nodup_append.mp p.distinct).2.1 (List.mem_range.mpr hi) (List.mem_range.mpr hj) eq

theorem carries_edge {i : Nat} (hi : i < 2697) {j : Nat} (h : hasEdge (F0 j) (E0 i) = true) :
    carries (exteriorLabel flags ρ j) (side (fixed flags ρ) (E0 i)) := by
  have pos := ordered i hi
  obtain ⟨a,b⟩ := (CanB.hasEdge_iff_corners _ _ pos).mp h
  exact sorted p.fixed_inj pos a b

theorem ext_mem {i : Nat} (hi : i < 2697) :
    side (fixed flags ρ) (E0 i) ∈ edgeLabels (faceLabels d) := by
  obtain ⟨hj,first,_⟩ := inc_spec i hi
  exact side_mem p.mesh (p.external _ hj) (p.carries_edge hi first)

theorem ext_inj {i j : Nat} (hi : i < 2697) (hj : j < 2697)
    (eq : extEdge d flags ρ i = extEdge d flags ρ j) : i = j :=
  E0_inj hi hj (side_inj p.fixed_inj (ordered i hi) (ordered j hj)
    (idx_inj (p.ext_mem hi) (p.ext_mem hj) eq))

theorem nonport (i : Nat) (hi : i < 2697) (np : isPortB (E0 i) = false) :
    Hinge.Pair (Regions.first M (extEdge d flags ρ i)) (second M (extEdge d flags ρ i))
      (extFace d flags ρ (I0 i).1) (extFace d flags ρ (I0 i).2) := by
  obtain ⟨lo,hlo,rest⟩ := inc_spec i hi
  rcases rest with ⟨port,_⟩|⟨_,lt,high,hhi,_⟩
  · exact Bool.noConfusion (np.symm.trans port)
  · exact pair p.mesh (p.external _ lo) (p.external _ high)
      (fun eq => Nat.ne_of_lt lt (p.outer_inj lo high eq)) (p.carries_edge hi hlo)
      (p.carries_edge hi hhi)

theorem links : ExteriorFrame.links M (extFace d flags ρ) (extEdge d flags ρ) := by
  intro i hi h
  have hp : isPortB (lk 64 CE (0,0) i) = false := h
  rw [lkE] at hp
  have result := p.nonport i hi hp
  rw [← lkI] at result
  exact result

omit p in
private theorem port_face (flags : List Bool) (c : Nat) (hc : c < 3) :
    ∃ t ∈ ColumnFaces.faces flags, corner t (E0 (portIdx c)).1 ∧ corner t (E0 (portIdx c)).2 := by
  rw [(E0_port c hc).1]
  have three : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases three with rfl|rfl|rfl
  · exact ⟨_,ColumnFaces.last flags,.inl rfl,.inr (.inl rfl)⟩
  · exact ⟨(1,2,3),by simp [ColumnFaces.faces],.inl rfl,.inr (.inl rfl)⟩
  · exact ⟨(2,0,3),by simp [ColumnFaces.faces],.inr (.inl rfl),.inl rfl⟩

omit p in
private theorem port_equal (flags : List Bool) (ρ : Nat → Nat) (c : Nat) (hc : c < 3) :
    side (fixed flags ρ) (E0 (portIdx c)) = side ρ (E0 (portIdx c)) := by
  rw [(E0_port c hc).1]
  have three : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases three with rfl|rfl|rfl <;> rfl

theorem port_link (c : Nat) (hc : c < 3) :
    ∃ x ∈ (patch d flags ρ).faces,
      Hinge.Pair (Regions.first M (extEdge d flags ρ (portIdx c)))
        (second M (extEdge d flags ρ (portIdx c))) x
        (extFace d flags ρ (I0 (portIdx c)).1) := by
  have hi := (E0_port c hc).2
  obtain ⟨t,mem,tx,ty⟩ := port_face flags c hc
  have ht := (ColumnFaces.face_iff _ _).mp mem
  obtain ⟨lo,hlo,_⟩ := inc_spec _ hi
  have firstSide : carries (stamp ρ t) (side (fixed flags ρ) (E0 (portIdx c))) := by
    rw [port_equal _ _ c hc]
    exact sorted p.inj (ordered _ hi) tx ty
  exact ⟨num d ρ t,List.mem_map_of_mem mem,
    pair p.mesh (p.labelled ht) (p.external _ lo) (p.separated ht lo)
      firstSide (p.carries_edge hi hlo)⟩

theorem outer_face (i : Nat) (hi : i < 2697) :
    Regions.first M (extEdge d flags ρ i) = extFace d flags ρ (I0 i).1 ∨
    second M (extEdge d flags ρ i) = extFace d flags ρ (I0 i).1 := by
  by_cases special : ∃ c, c < 3 ∧ i = port 1 c
  · obtain ⟨c,hc,rfl⟩ := special
    rw [port_eq 1 c hc]
    obtain ⟨_,_,pair⟩ := p.port_link c hc
    exact pair.elim (fun h => .inr h.2) (fun h => .inl h.1)
  · have np := nonport_of_ne 1 i hi (fun c hc he => special ⟨c,hc,he⟩)
    exact (p.nonport i hi np).elim (fun h => .inl h.1) (fun h => .inr h.2)

theorem disjoint (i : Nat) (hi : i < 2697) :
    extEdge d flags ρ i ∉ (patch d flags ρ).edges := by
  intro mem
  have sides := p.full.inside _ mem
  have bad : extFace d flags ρ (I0 i).1 ∈ (patch d flags ρ).faces := by
    rcases p.outer_face i hi with left|right
    · exact left ▸ sides.1
    · exact right ▸ sides.2
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp bad
  have face := (ColumnFaces.face_iff _ _).mp hf
  have bound := (inc_spec i hi).1
  exact p.separated face bound (idx_inj (p.labelled face) (p.external _ bound) eq)

theorem edge_count : M.edges.length = 3 * ColumnFaces.number flags + 2697 := by
  have e := Val.meshFromData_edge_count d M p.mesh
  have f := p.labels.length_eq
  simp only [allLabels,faceLabels,List.length_append,List.length_map,List.length_range,
    ColumnFaces.count] at f
  omega

theorem partition :
    ((patch d flags ρ).edges ++ (List.range 2697).map (extEdge d flags ρ)).Perm
      (List.range M.edges.length) := by
  apply ColumnFaces.exact_of_cover
  · refine List.nodup_append.mpr ⟨p.edge_unique,
      map_nodup List.nodup_range (fun _ hi _ hj =>
        p.ext_inj (List.mem_range.mp hi) (List.mem_range.mp hj)),?_⟩
    intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact p.disjoint i (List.mem_range.mp hi) (he ▸ hx)
  · intro e he
    apply List.mem_range.mpr
    rcases List.mem_append.mp he with inner|ext
    · obtain ⟨_,mem,rfl⟩ := List.mem_map.mp inner
      exact index_bound p.mesh (p.marked mem).2
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ext
      exact index_bound p.mesh (p.ext_mem (List.mem_range.mp hi))
  · simp only [patch,List.length_append,List.length_map,List.length_range,p.edge_count,
      InsertedEdges.length,ColumnFaces.number]

def join : ExteriorFrame.Join M flags where
  patch := patch d flags ρ
  index := p.full
  numbered := p.numbered
  boundary := p.boundary
  face := extFace d flags ρ
  edge := extEdge d flags ρ
  check := p.links
  partition := p.partition

theorem ports : ExteriorRoute.Ports p.join := p.port_link

theorem attachment : ExteriorRoute.Attach p.join := by
  refine ⟨p.ports,?_⟩
  intro y hy
  have faces := (HullEdgeIncidence.meshFromData_decomposition _ _ p.mesh).2.1
  have bound : y < (faceLabels d).length := by
    simpa only [faces,faceLabels,List.length_map] using hy
  have all := p.labels.subset (List.getElem_mem bound)
  have pos := (PropW.BodyView.facets_nodup d M p.mesh).idxOf_getElem y bound
  rcases List.mem_append.mp all with inner|ext
  · obtain ⟨f,hf,eq⟩ := List.mem_map.mp inner
    exact .inl (List.mem_map.mpr ⟨f,hf,(congrArg (number d) eq).trans pos⟩)
  · obtain ⟨i,hi,eq⟩ := List.mem_map.mp ext
    exact .inr ⟨i,List.mem_range.mp hi,((congrArg (number d) eq).trans pos).symm⟩

theorem exterior :
    RowRoute.Exterior (ExteriorFrame.frame p.join) (ExteriorRoute.outside p.join) :=
  ExteriorRoute.exterior p.join p.attachment

end Body
end Bridge.RegisteredPatch
