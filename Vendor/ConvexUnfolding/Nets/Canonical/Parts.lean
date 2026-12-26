module

public import ConvexUnfolding.Nets.Canonical.PartsData
public import ConvexUnfolding.Nets.Canonical.X1PropC

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The canonical exterior's three-tree check

This discharges the inherited closed `CanB.PartsOK` obligation. A component
lookup is reduced symbolically to its certified root label; the only concrete
checks are the short table traversals in `PartsData`. No full component-list
normalization is used.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

/-- Membership in one fast component is equality of the certified labels. -/
theorem all_part_contains (r q : Nat) (hq : q < 1797) :
    (((List.range 1797).filter allV).filter
      (fun g => lk 64 DecodeData.L_all 0 g == lk 64 DecodeData.L_all 0 r)).contains q =
      (lk 64 DecodeData.L_all 0 q == lk 64 DecodeData.L_all 0 r) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_filter, List.mem_range, allV, hq]

/-- The component search is a three-way test of the certified root label. -/
theorem all_partIdx (q : Nat) (hq : q < 1797) :
    partIdx (partsFast allV DecodeData.L_all [0, 1, 141]) q =
      if lk 64 DecodeData.L_all 0 q = 0 then 0 else
      if lk 64 DecodeData.L_all 0 q = 1 then 1 else
      if lk 64 DecodeData.L_all 0 q = 141 then 2 else 3 := by
  unfold partIdx partsFast
  simp only [List.map, List.findIdx_cons, List.findIdx_nil,
    all_root_labels.1, all_root_labels.2.1, all_root_labels.2.2]
  by_cases h0 : lk 64 DecodeData.L_all 0 q = 0
  · simp [h0, hq, allV]
  · by_cases h1 : lk 64 DecodeData.L_all 0 q = 1
    · simp [h1, hq, allV]
    · by_cases h141 : lk 64 DecodeData.L_all 0 q = 141
      · simp [h141, hq, allV]
      · simp [h0, h1, h141]

theorem all_partIdx_one (q : Nat) (hq : q < 1797) :
    (partIdx (partsFast allV DecodeData.L_all [0, 1, 141]) q == 1) =
      (lk 64 DecodeData.L_all 0 q == 1) := by
  rw [all_partIdx q hq]
  by_cases h0 : lk 64 DecodeData.L_all 0 q = 0
  · simp [h0]
  · by_cases h1 : lk 64 DecodeData.L_all 0 q = 1
    · simp [h1]
    · by_cases h141 : lk 64 DecodeData.L_all 0 q = 141
      · simp [h141]
      · simp [h0, h1, h141]

theorem all_b_contains (q : Nat) (hq : q < 1797) :
    bList.contains q = (lk 64 DecodeData.L_all 0 q == 1) := by
  rw [← all_b_filter]
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_filter, List.mem_range, hq]

/-- The formerly open closed three-tree Boolean is now proved. -/
theorem parts_ok : PartsOK := by
  obtain ⟨hb0, hb1, hb2, hl0, hl1, hl2⟩ := all_bridge_labels
  have h0 := all_partIdx (I0 (portIdx 0)).1 hb0
  have h1 := all_partIdx (I0 (portIdx 1)).1 hb1
  have h2 := all_partIdx (I0 (portIdx 2)).1 hb2
  rw [hl0] at h0
  rw [hl1] at h1
  rw [hl2] at h2
  simp at h0 h1 h2
  unfold PartsOK partsB
  rw [all_root_filter]
  simp only [List.map, List.getD_cons_zero, List.getD_cons_succ]
  rw [h0, h1, h2]
  have hlen : (partsFast allV DecodeData.L_all [0, 1, 141]).length = 3 := by
    simp only [partsFast, List.length_map, List.length_cons, List.length_nil]
  rw [hlen]
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true]
  refine ⟨⟨⟨⟨True.intro, by decide⟩, by decide⟩, by decide⟩, ?_⟩
  intro q hq
  have hlt := List.mem_range.mp hq
  rw [all_partIdx_one q hlt, all_b_contains q hlt]

/-- The exact three-tree proposition consumed by inherited canonical X1. -/
theorem parts_e0 : PartsE0 := ConvexUnfolding.SectionI.CanB.partsE0 parts_ok

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.parts_ok
#print axioms ConvexUnfolding.SectionJ.Canonical.parts_e0
