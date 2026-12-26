import Bridge.ExteriorFrame

namespace Bridge.DiskPairs
open ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def localPair (offset i : Nat) : Nat × Nat :=
  let a := readPair CILit i
  (a.1 - offset, a.2 - offset)

def pairs := guardIds0.map (localPair 0)

def low (i : Nat) (x : Nat × Nat) : Bool := (137*x.1+x.2) / 2^i % 2 == 0

def order : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, xs => xs
  | i+1, xs =>
    let ys := order i xs
    ys.filter (low i) ++ ys.filter (fun z => !(low i z))

theorem perm (k : Nat) (xs : List (Nat × Nat)) : (order k xs).Perm xs := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ i ih => exact (List.filter_append_perm (low i) _).trans ih

def same (w : Nat × Nat) : Prop :=
  order 15 ((windowIds w).map (localPair w.1)) = order 15 pairs

theorem match0 : same (0,137) := by
  unfold same
  rw [guardIds0_checked]
  decide +kernel

theorem match1 : same (144,137) := by
  unfold same
  rw [guardIds1_checked]
  decide +kernel

theorem match2 : same (287,137) := by
  unfold same
  rw [guardIds2_checked]
  decide +kernel

theorem match3 : same (424,137) := by
  unfold same
  rw [guardIds3_checked]
  decide +kernel

theorem match4 : same (562,137) := by
  unfold same
  rw [guardIds4_checked]
  decide +kernel

theorem match5 : same (700,137) := by
  unfold same
  rw [guardIds5_checked]
  decide +kernel

theorem match6 : same (837,137) := by
  unfold same
  rw [guardIds6_checked]
  decide +kernel

theorem match7 : same (974,137) := by
  unfold same
  rw [guardIds7_checked]
  decide +kernel

theorem match8 : same (1111,137) := by
  unfold same
  rw [guardIds8_checked]
  decide +kernel

theorem match9 : same (1248,137) := by
  unfold same
  rw [guardIds9_checked]
  decide +kernel

theorem match10 : same (1385,137) := by
  unfold same
  rw [guardIds10_checked]
  decide +kernel

theorem match11 : same (1523,137) := by
  unfold same
  rw [guardIds11_checked]
  decide +kernel

theorem match12 : same (1660,137) := by
  unfold same
  rw [guardIds12_checked]
  decide +kernel

theorem all (w : Nat × Nat) (mem : w ∈ guardWindows) :
    ((windowIds w).map (localPair w.1)).Perm pairs := by
  have eq : same w := by
    simp only [guardWindows,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact match0
    · exact match1
    · exact match2
    · exact match3
    · exact match4
    · exact match5
    · exact match6
    · exact match7
    · exact match8
    · exact match9
    · exact match10
    · exact match11
    · exact match12
  unfold same at eq
  exact (perm 15 _).symm.trans (List.Perm.trans (List.Perm.of_eq eq) (perm 15 pairs))

end Bridge.DiskPairs
