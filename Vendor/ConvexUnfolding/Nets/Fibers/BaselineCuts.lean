module

public import ConvexUnfolding.Nets.Fibers.MaskCuts

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Cut labels at the baseline vertices are upper edges

Proved (every `N`, every mask `m`):
* `dataE`: every exterior label (`ExteriorMeshData.extEdgesLit`) at `C_c` (`78, 79, 148`) has both
  ends below `285` and is an edge of an upper source-free face (`decide +kernel`);
* `hKC_of`: `Kmask N m (baseOf c) v → UpEdge (baseOf c) v` for `c ∈ {0,1,2}`, i.e. the hypothesis
  `hKC` of `L43R.lemma43_mesh_rev` for the cut relation of a mask.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.BC

open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionI.Fib.L43 ConvexUnfolding.SectionI.Fib.MC

/-- Boolean form of `UpEdge`. -/
def upEdgeB (u v : Nat) : Bool := u != v && upperFaces.any (fun f => inFace f u && inFace f v)

/-- Exterior labels at `C_c` are upper edges between unshifted vertices. -/
def dataE (c : Nat) : Bool :=
  extEdgesLit.all (fun d => !(d.1 == baseOf c || d.2 == baseOf c) ||
    (decide (d.1 < 285) && decide (d.2 < 285) && upEdgeB d.1 d.2))

theorem dataE0 : dataE 0 = true := by decide +kernel
theorem dataE1 : dataE 1 = true := by decide +kernel
theorem dataE2 : dataE 2 = true := by decide +kernel

theorem upEdge_of (u v : Nat) (h : upEdgeB u v = true) : UpEdge u v ∧ UpEdge v u := by
  unfold upEdgeB at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hne, hany⟩ := h
  obtain ⟨f, hf, hfu⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true] at hfu
  exact ⟨⟨hne, f, hf, hfu.1, hfu.2⟩, ⟨fun h => hne h.symm, f, hf, hfu.2, hfu.1⟩⟩

/-- **`hKC` for the cut relation of a mask.** -/
theorem hKC_of (N : Nat) (m : List Bool) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    ∀ v, Kmask N m (baseOf c) v → UpEdge (baseOf c) v := by
  have hb : baseOf c = 78 ∨ baseOf c = 79 ∨ baseOf c = 148 := by
    obtain ⟨h0, h1, h2⟩ := base_vals
    rcases hc with rfl | rfl | rfl
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  have hd : dataE c = true := by
    rcases hc with rfl | rfl | rfl
    · exact dataE0
    · exact dataE1
    · exact dataE2
  intro v hK
  obtain ⟨p, hp, hl, _⟩ := hK
  have hmem : (min (baseOf c) v, max (baseOf c) v) ∈ extEdges N ++ srcEdges N := by
    rw [← hl, getD_lt _ _ hp]
    exact (fullLabels_perm N).mem_iff.mp (List.getElem_mem hp)
  rcases List.mem_append.mp hmem with h | h
  · unfold extEdges at h
    obtain ⟨d, hdm, hdd⟩ := List.mem_map.mp h
    have hall := List.all_eq_true.mp hd d hdm
    unfold shiftPair at hdd
    have h1 := congrArg Prod.fst hdd
    have h2 := congrArg Prod.snd hdd
    simp only [] at h1 h2
    have hin : d.1 = baseOf c ∨ d.2 = baseOf c := by
      have s1 : sh N d.1 = d.1 ∨ sh N d.1 ≥ 285 + N := by
        unfold sh ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift; split <;> omega
      have s2 : sh N d.2 = d.2 ∨ sh N d.2 ≥ 285 + N := by
        unfold sh ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift; split <;> omega
      rcases Nat.le_total (baseOf c) v with hcv | hcv
      · rw [Nat.min_eq_left hcv] at h1
        rcases s1 with s | s
        · exact Or.inl (s ▸ h1)
        · omega
      · rw [Nat.max_eq_left hcv] at h2
        rcases s2 with s | s
        · exact Or.inr (s ▸ h2)
        · omega
    have hcond : (d.1 == baseOf c || d.2 == baseOf c) = true := by
      rcases hin with h | h <;> simp [h]
    simp only [hcond, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨⟨hd1, hd2⟩, hup⟩ := hall
    have e1 : sh N d.1 = d.1 := by
      unfold sh ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift; simp [hd1]
    have e2 : sh N d.2 = d.2 := by
      unfold sh ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift; simp [hd2]
    rw [e1] at h1; rw [e2] at h2
    obtain ⟨u1, u2⟩ := upEdge_of d.1 d.2 hup
    rcases Nat.le_total (baseOf c) v with hcv | hcv
    · rw [Nat.min_eq_left hcv] at h1; rw [Nat.max_eq_right hcv] at h2
      rw [h1, h2] at u1; exact u1
    · rw [Nat.min_eq_right hcv] at h1; rw [Nat.max_eq_left hcv] at h2
      rw [h1, h2] at u2; exact u2
  · exfalso
    unfold srcEdges at h
    obtain ⟨j, hj, hjd⟩ := List.mem_map.mp h
    obtain ⟨e1, e2⟩ := srcEdge_ends N j (List.mem_range.mp hj)
    rw [hjd] at e1 e2
    simp only [] at e1 e2
    unfold Src at e1 e2
    rcases Nat.le_total (baseOf c) v with hcv | hcv
    · rw [Nat.min_eq_left hcv] at e1; omega
    · rw [Nat.max_eq_left hcv] at e2; omega

end ConvexUnfolding.SectionI.Fib.BC
