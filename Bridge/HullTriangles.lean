import Bridge.HullBody

namespace Bridge.HullTriangles
open ConvexUnfolding BinaryTarget SectionI Val RationalArea
open SectionH.CountingExterior.ExteriorMesh (F0)
open Column HullRows RegisteredPatch HullLabels
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

variable (flags : List Bool)

def ext (i : Nat) : Triangle :=
  let t := F0 i
  (shift flags t.1,shift flags t.2.1,shift flags t.2.2)

def Every (P : Triangle → Prop) : Prop :=
  (∀ t ∈ ColumnFaces.faces flags, P t) ∧ ∀ i, i < 1797 → P (ext flags i)

theorem Every.imp {P Q : Triangle → Prop} (h : Every flags P)
    (step : ∀ t, P t → Q t) : Every flags Q :=
  ⟨fun t ht => step t (h.1 t ht),fun i hi => step _ (h.2 i hi)⟩

theorem corners : Every flags (fun t =>
    t.1 < vertices flags ∧ t.2.1 < vertices flags ∧ t.2.2 < vertices flags) := by
  have bounded (t : Triangle) (h : Con.sortLabel t ∈ allLabels flags id) :
      t.1 < vertices flags ∧ t.2.1 < vertices flags ∧ t.2.2 < vertices flags := by
    have high := (HullLabels.ordered _ _ h).2.2
    change max t.1 (max t.2.1 t.2.2) < _ at high
    omega
  refine ⟨fun t ht => bounded t (List.mem_append.mpr (.inl ?_)),
    fun i hi => bounded _ (List.mem_append.mpr (.inr ?_))⟩
  · exact List.mem_map.mpr ⟨_,ht,rfl⟩
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem sort_support {vs : List Q3} {a b c : Nat} (h : StrictTri vs a b c) :
    let f := Con.sortLabel (a,b,c)
    StrictTri vs f.a f.b f.c := by
  dsimp only
  rw [← sort3_eq_sortLabel]
  unfold sort3
  split <;> split <;> try split
  all_goals first
    | exact h
    | exact strictTri_swap12 h
    | exact strictTri_swap23 h
    | exact strictTri_cycle h
    | exact strictTri_cycle (strictTri_cycle h)
    | exact strictTri_swap12 (strictTri_cycle h)

variable (vs : List Q3) (A : Triangle → Rat) (B : Nat → Rat)

def Supports := Every flags (fun t => StrictTri vs t.1 t.2.1 t.2.2)

def Exact (t : Triangle) (a : Rat) : Prop :=
  0 < a ∧ a * a = tri (pointAt vs t.1) (pointAt vs t.2.1) (pointAt vs t.2.2)

structure Areas : Prop where
  column : ∀ t ∈ ColumnFaces.faces flags, Exact vs t (A t)
  exterior : ∀ i, i < 1797 → Exact vs (ext flags i) (B i)

def records : List (FacetLabel × Rat) :=
  ((ColumnFaces.faces flags).map fun t => (Con.sortLabel t,A t)) ++
  ((List.range 1797).map fun i => (Con.sortLabel (ext flags i),B i))

def area (f : FacetLabel) : Rat :=
  ((records flags A B).getD ((allLabels flags id).idxOf f) (f,0)).2

theorem records_map : (records flags A B).map Prod.fst = allLabels flags id := by
  rw [records,List.map_append,List.map_map,List.map_map]
  rfl

theorem read {f : FacetLabel} {a : Rat} (h : (f,a) ∈ records flags A B) :
    area flags A B f = a := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
  have nd := HullLabels.distinct flags
  rw [← records_map flags A B] at nd
  have addr := nd.idxOf_getElem i (by simpa using hi)
  rw [List.getElem_map,eq] at addr
  rw [area,← records_map flags A B,addr,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi,eq]
  rfl

theorem column_area (t : Triangle) (h : t ∈ ColumnFaces.faces flags) :
    area flags A B (Con.sortLabel t) = A t :=
  read flags A B (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨t,h,rfl⟩)))

theorem exterior_area (i : Nat) (hi : i < 1797) :
    area flags A B (Con.sortLabel (ext flags i)) = B i :=
  read flags A B (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)))

theorem sorted_records :
    (HullBody.body flags vs (area flags A B)).faces =
    (records flags A B).mergeSort Con.recordLE := by
  let pair := fun f => (f,area flags A B f)
  have unsorted : (allLabels flags id).map pair = records flags A B := by
    rw [← records_map flags A B,List.map_map]
    conv => rhs; rw [← List.map_id (records flags A B)]
    apply List.map_congr_left
    rintro ⟨f,a⟩ h
    change (f,area flags A B f) = (f,a)
    rw [read flags A B h]
  change ((allLabels flags id).mergeSort Con.labelLE).map pair = _
  rw [List.map_mergeSort (r := Con.labelLE) (s := Con.recordLE) (f := pair)
    (fun _ _ _ _ => rfl),unsorted]

theorem strict (h : Supports flags vs) : HullBody.Supports flags vs := by
  intro f mem
  rcases List.mem_append.mp mem with column|outer
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp column
    exact sort_support (h.1 _ ht)
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp outer
    exact sort_support (h.2 i (List.mem_range.mp hi))

theorem exact_areas (h : Areas flags vs A B) :
    HullBody.Areas flags vs (area flags A B) := by
  have stamp_area (t : Triangle) (ok : Exact vs t (area flags A B (Con.sortLabel t))) :
      let f := Con.sortLabel t
      0 < area flags A B f ∧ area flags A B f * area flags A B f =
        tri (pointAt vs f.a) (pointAt vs f.b) (pointAt vs f.c) := by
    obtain ⟨x,y,z⟩ := t
    dsimp only
    rw [tri_sortLabel (pointAt vs)]
    exact ok
  intro f mem
  rcases List.mem_append.mp mem with column|outer
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp column
    apply stamp_area t
    rw [column_area flags A B t ht]
    exact h.column _ ht
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp outer
    apply stamp_area (ext flags i)
    rw [exterior_area flags A B i (List.mem_range.mp hi)]
    exact h.exterior _ (List.mem_range.mp hi)

theorem geometry (len : vs.length = vertices flags)
    (sup : Supports flags vs) (areas : Areas flags vs A B) :
    HullBody.Geometry flags vs (area flags A B) :=
  ⟨len,strict flags vs sup,exact_areas flags vs A B areas⟩

theorem accepted (len : vs.length = vertices flags)
    (sup : Supports flags vs) (areas : Areas flags vs A B) :
    ∃ M, BinaryTarget.parseMesh (HullBody.word flags vs (area flags A B)) = some M ∧
      RegisteredPatch.Body (HullBody.data flags vs (area flags A B)) M flags id :=
  (geometry flags vs A B len sup areas).accepted

end Bridge.HullTriangles
