import Bridge.Partition
import ConvexUnfolding.Nets.Tables.SaturationIndices

namespace Bridge.ExteriorFrame
open ConvexUnfolding MaskAdapter Regions
open ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

def region (face edge : Nat → Nat) (w : Nat × Nat) : Block :=
  ⟨(windowFaces w).map face,(windowIds w).map edge⟩

def links (M : Mesh) (face edge : Nat → Nat) : Prop :=
  ∀ i, i < 2697 → portLabel (readPair CELit i) = false →
    Hinge.Pair (first M (edge i)) (second M (edge i))
      (face (readPair CILit i).1) (face (readPair CILit i).2)

variable {M : Mesh} {face edge : Nat → Nat}

theorem inside (ok : links M face edge) (w : Nat × Nat) :
    (region face edge w).Inside M := by
  intro i hi
  change i ∈ (windowIds w).map edge at hi
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hi
  unfold windowIds at mem
  obtain ⟨range,h⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨notPort,l⟩,r⟩ := h
  have le : face (readPair CILit j).1 ∈ (windowFaces w).map face := by
    exact List.mem_map_of_mem (List.contains_iff_mem.mp ((window_contains ..).trans l))
  have ri : face (readPair CILit j).2 ∈ (windowFaces w).map face := by
    exact List.mem_map_of_mem (List.contains_iff_mem.mp ((window_contains ..).trans r))
  rcases ok j (List.mem_range.mp range) notPort with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]; exact ⟨le,ri⟩
  · rw [a,b]; exact ⟨ri,le⟩

theorem covered (face edge : Nat → Nat) :
    (requiredIds.map edge ++ (guardWindows.map (region face edge)).flatMap Block.edges ++
      (baselineWindows.map (region face edge)).flatMap Block.edges).Perm
      ((List.range 2697).map edge) := by
  have eq (ws : List (Nat × Nat)) :
      (ws.map (region face edge)).flatMap Block.edges = (ws.map windowIds).flatten.map edge := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.map_cons,List.flatMap_cons,ih,List.map_cons,List.flatten_cons,List.map_append]
      exact congrArg (· ++ _) (show (region face edge w).edges = (windowIds w).map edge from rfl)
  rw [eq,eq,guardIds_windows,baselineIds_windows]
  have p := pieces_perm.map edge
  simpa only [allPieces,List.flatten_cons,List.flatten_append,List.map_append,
    List.append_assoc] using p

theorem rows (ok : links M face edge) (k : Nat) (ws : List (Nat × Nat))
    (lengths : ∀ w ∈ ws, w.2 = k) :
    ∀ r ∈ ws.map (region face edge), r.faces.length = k ∧ r.Inside M := by
  intro r mem
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp mem
  exact ⟨by simp [region,windowFaces,lengths w h],inside ok w⟩

structure Join (M : Mesh) (flags : List Bool) where
  patch : Block
  index : Hinge.Full (Bridge.Column.build flags).faces patch.faces (first M) (second M) patch.edges
  numbered : patch.faces.Nodup
  boundary : M.faces.length = patch.faces.length + 1797
  face : Nat → Nat
  edge : Nat → Nat
  check : links M face edge
  partition : (patch.edges ++ (List.range 2697).map edge).Perm (List.range M.edges.length)

variable {flags : List Bool}

theorem guard_size : ∀ w ∈ guardWindows, w.2 = 137 := by decide +kernel
theorem base_size : ∀ w ∈ baselineWindows, w.2 = 3 := by decide +kernel

def frame (p : Join M flags) : Frame M where
  flags := flags
  patch := p.patch
  index := p.index
  numbered := p.numbered
  boundary := p.boundary
  other := requiredIds.map p.edge
  guards := guardWindows.map (region p.face p.edge)
  bases := baselineWindows.map (region p.face p.edge)
  other_count := by rw [List.length_map,requiredIds_length]
  guard_count := rfl
  base_count := rfl
  guard_rows := rows p.check 137 guardWindows guard_size
  base_rows := rows p.check 3 baselineWindows base_size
  partition := by
    simp only [List.append_assoc]
    exact ((covered p.face p.edge).append_left p.patch.edges |>
      (fun h => by simpa only [List.append_assoc] using h.trans p.partition))

end Bridge.ExteriorFrame
