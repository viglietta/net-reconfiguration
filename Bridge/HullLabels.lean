import Bridge.RegisteredJoin
import ConvexUnfolding.Nets.Validation.BitsSchedule

namespace Bridge.HullLabels
open Column ColumnFaces HullRows RegisteredPatch
open ConvexUnfolding BinaryTarget SectionI Val
open SectionH.CountingExterior.ExteriorMesh (F0 extFaces0 lengths_ok)
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

abbrev shift (fs : List Bool) := fixed fs id
abbrev vertices (fs : List Bool) := 901 + ColumnFaces.number fs

theorem shift_lt (fs : List Bool) {x y : Nat} (h : x < y) : shift fs x < shift fs y := by
  simp only [shift,fixed,id_eq]; split <;> split <;> omega

theorem mono (fs : List Bool) (x y : Nat) (h : x ≤ y) : shift fs x ≤ shift fs y := by
  simp only [shift,fixed,id_eq]; split <;> split <;> omega

theorem inject (fs : List Bool) : Injective (shift fs) := by
  intro x y eq
  simp only [shift,fixed,id_eq] at eq
  split at eq <;> split at eq <;> omega

theorem outside (fs : List Bool) (x : Nat) :
    shift fs x < 3 ∨ ColumnFaces.number fs + 3 ≤ shift fs x := by
  simp only [shift,fixed,id_eq]; split <;> omega

theorem sort_map (fs : List Bool) (f : Triangle) :
    stamp (shift fs) f = mapFL (shift fs) (Con.sortLabel f) :=
  sortLabel_map_mono _ (mono fs) f.1 f.2.1 f.2.2

theorem reference (fs : List Bool) :
    (List.range 1797).map (exteriorLabel fs id) =
      (baseFaces.map Con.sortLabel).map (mapFL (shift fs)) := by
  have length : baseFaces.length = 1797 := lengths_ok.2.2.1
  apply List.ext_getElem (by simp only [List.length_map,List.length_range,length])
  intro i hi _
  have lt : i < baseFaces.length := by simpa only [List.length_map,List.length_range,length] using hi
  rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_map]
  have eq : F0 i = baseFaces[i] := by
    change baseFaces.getD i (0,0,0) = _
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
    rfl
  rw [exteriorLabel,eq]
  exact sort_map fs _

private theorem ordered_local (fs : List Bool) (t : Triangle) (h : t ∈ faces fs) :
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ 3 ≤ t.2.2 := by
  have run (a z : Nat) (lo : 3 ≤ a) (lt : a < z) (mem : t ∈ series a z fs) :
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧ 3 ≤ t.2.2 := by
    clear h
    induction fs generalizing a z with
    | nil => simp [series] at mem; rw [mem]; simp; omega
    | cons s fs ih =>
      rw [series,List.mem_append] at mem
      rcases mem with curr|tail
      · cases s <;> simp [block] at curr <;> grind only
      · exact ih _ _ (by omega) (by cases s <;> simp) tail
  simp only [faces,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl)|h
  · decide
  · decide
  · exact run 3 4 (by decide) (by decide) h

private theorem within (fs : List Bool) (t : Triangle) (h : t ∈ faces fs) :
    3 ≤ (stamp id t).c ∧ (stamp id t).c < ColumnFaces.number fs + 3 := by
  have two := (ordered_local fs t h).2.2.2
  have bounds := (built fs).1.invariant.1.1 t
  have mem := (face_iff fs t).mp h
  have a := bounds _ mem (show corner t t.1 from .inl rfl)
  have b := bounds _ mem (show corner t t.2.1 from .inr (.inl rfl))
  have c := bounds _ mem (show corner t t.2.2 from .inr (.inr rfl))
  rw [size] at a b c
  change 3 ≤ max t.1 (max t.2.1 t.2.2) ∧ max t.1 (max t.2.1 t.2.2) < _ + 3
  unfold ColumnFaces.number
  omega

theorem distinct (fs : List Bool) : (allLabels fs id).Nodup := by
  rw [allLabels,reference,List.nodup_append]
  refine ⟨map_nodup (ColumnFaces.distinct fs) ?_,map_nodup base_nodup ?_,?_⟩
  · intro a ha b hb eq
    have good := (built fs).1.invariant.1
    apply good.2.1 a b ((face_iff _ _).mp ha) ((face_iff _ _).mp hb)
    intro x
    change Con.sortLabel a = Con.sortLabel b at eq
    have h := congrArg (fun f => containsVertex f x) eq
    exact (CanB.containsVertex_sortLabel a x).symm.trans (by rw [h]; exact CanB.containsVertex_sortLabel b x)
  · intro a _ b _ eq
    obtain ⟨x,y,z⟩ := a
    obtain ⟨u,v,w⟩ := b
    simp only [mapFL,FacetLabel.mk.injEq] at eq
    rw [inject fs eq.1,inject fs eq.2.1,inject fs eq.2.2]
  · intro a ha b hb eq
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp ha
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hb
    have rim := within fs t mem
    rw [eq] at rim
    have gap := outside fs f.c
    simp only [mapFL] at rim
    omega

theorem ordered (fs : List Bool) (f : FacetLabel) (h : f ∈ allLabels fs id) :
    f.a < f.b ∧ f.b < f.c ∧ f.c < vertices fs := by
  rw [allLabels,reference,List.mem_append] at h
  rcases h with patch|ext
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp patch
    obtain ⟨a,b,c,_⟩ := ordered_local fs t ht
    have bound := (within fs t ht).2
    obtain ⟨ab,bc⟩ := sortLabel_strict _ _ _ ⟨a,b,c⟩
    refine ⟨ab,bc,?_⟩
    unfold vertices
    omega
  · obtain ⟨s,mem,rfl⟩ := List.mem_map.mp ext
    obtain ⟨⟨x,y,z⟩,m,rfl⟩ := List.mem_map.mp mem
    have hd := of_decide_eq_true (List.all_eq_true.mp base_distinct_labels _ m)
    have hb := base_le _ m
    obtain ⟨a,b⟩ := sortLabel_strict x y z hd
    have c := (sortLabel_mem x y z).2.2
    simp only at hb
    refine ⟨shift_lt fs a,shift_lt fs b,?_⟩
    change shift fs (Con.sortLabel (x,y,z)).c < vertices fs
    simp only [shift,fixed,id_eq,vertices]
    split <;> omega

end Bridge.HullLabels
