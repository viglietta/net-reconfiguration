module

public import ConvexUnfolding.Nets.Fibers.BaselineCuts

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Lemma 4.3 inputs `hKX`, `hKH`, `hreq` for the cut relation of a mask

Proved (every `N`, every mask `m`, `c ∈ {0,1,2}`):
* `dataX0..2`, `dataH0..2` (`decide +kernel` over the 2,697 exterior labels): every exterior label at
  `X_c`, resp. at a helper of guard `c`, joins two vertices below `285` and is an edge of an upper
  source-free face; `dataR`: every required label at a root is an exterior label below `285`;
* `ext_cut` (generic): a cut label at a vertex `a < 285` of a class checked by `dataP` is an upper
  edge or a source label;
* `hKX_of`: `Kmask N m c v → UpEdge c v ∨ SrcEdge N c v` (hypothesis `hKX` of
  `L43R.lemma43_mesh_rev`);
* `hKH_of`: `isHelper (guardOf c) u → Kmask N m u v → UpEdge u v` (`hKH`);
* `D1_of_decode`, `hreq_of`: if the exterior part `extPart 2697 (extPos N) m` passes
  `ExteriorDecode.decode N` (the interface's `DecodedSpec`), then no required label at `X_c` is cut
  (`hreq`).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.MD

open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionI.Fib.G4 ConvexUnfolding.SectionI.Fib.L43 ConvexUnfolding.SectionI.Fib.MC

/-- Exterior labels touching the class `P` are upper edges between unshifted vertices. -/
def dataP (P : Nat → Bool) : Bool :=
  extEdgesLit.all (fun d => !(P d.1 || P d.2) ||
    (decide (d.1 < 285) && decide (d.2 < 285) && BC.upEdgeB d.1 d.2))

theorem dataX0 : dataP (fun v => v == 0) = true := by decide +kernel
theorem dataX1 : dataP (fun v => v == 1) = true := by decide +kernel
theorem dataX2 : dataP (fun v => v == 2) = true := by decide +kernel
theorem dataH0 : dataP (isHelper (guardOf 0)) = true := by decide +kernel
theorem dataH1 : dataP (isHelper (guardOf 1)) = true := by decide +kernel
theorem dataH2 : dataP (isHelper (guardOf 2)) = true := by decide +kernel
theorem starts : (guardOf 0).vertexStart = 10 ∧ (guardOf 1).vertexStart = 80 ∧ (guardOf 2).vertexStart = 149 := by
  decide +kernel

/-- Required labels at a root are exterior labels below `285`. -/
def dataRB : Bool :=
  ExteriorDecode.required0.all (fun d => !(decide (d.1 < 3) || decide (d.2 < 3)) ||
    (extEdgesLit.contains d && decide (d.2 < 285)))

theorem dataR : dataRB = true := by decide +kernel

theorem sh_small (N a : Nat) (h : a < 285) : sh N a = a := by
  unfold sh ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift; simp [h]

theorem sh_cases (N a : Nat) : (sh N a = a ∧ a < 285) ∨ 285 + N ≤ sh N a := by
  unfold sh ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift; split <;> omega

/-- **Generic.** A cut label at a vertex `a < 285` of a class checked by `dataP` is an upper edge or
a source label. -/
theorem ext_cut (P : Nat → Bool) (hd : dataP P = true) (N : Nat) (m : List Bool) (a v : Nat)
    (ha : P a = true) (h285 : a < 285) (hK : Kmask N m a v) : UpEdge a v ∨ SrcEdge N a v := by
  obtain ⟨p, hp, hl, hb⟩ := hK
  have hmem : (min a v, max a v) ∈ extEdges N ++ srcEdges N := by
    rw [← hl, getD_lt _ _ hp]
    exact (fullLabels_perm N).mem_iff.mp (List.getElem_mem hp)
  rcases List.mem_append.mp hmem with h | h
  · left
    unfold extEdges at h
    obtain ⟨d, hdm, hdd⟩ := List.mem_map.mp h
    have hall := List.all_eq_true.mp hd d hdm
    unfold shiftPair at hdd
    have h1 := congrArg Prod.fst hdd
    have h2 := congrArg Prod.snd hdd
    simp only [] at h1 h2
    have hin : d.1 = a ∨ d.2 = a := by
      rcases Nat.le_total a v with hav | hav
      · rw [Nat.min_eq_left hav] at h1
        rcases sh_cases N d.1 with ⟨s, _⟩ | s
        · exact Or.inl (s ▸ h1)
        · omega
      · rw [Nat.max_eq_left hav] at h2
        rcases sh_cases N d.2 with ⟨s, _⟩ | s
        · exact Or.inr (s ▸ h2)
        · omega
    have hcond : (P d.1 || P d.2) = true := by
      rcases hin with h | h <;> simp [h, ha]
    simp only [hcond, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨⟨hd1, hd2⟩, hup⟩ := hall
    rw [sh_small N d.1 hd1] at h1; rw [sh_small N d.2 hd2] at h2
    obtain ⟨u1, u2⟩ := BC.upEdge_of d.1 d.2 hup
    rcases Nat.le_total a v with hav | hav
    · rw [Nat.min_eq_left hav] at h1; rw [Nat.max_eq_right hav] at h2
      rw [h1, h2] at u1; exact u1
    · rw [Nat.min_eq_right hav] at h1; rw [Nat.max_eq_left hav] at h2
      rw [h1, h2] at u2; exact u2
  · right
    unfold srcEdges at h
    obtain ⟨j, hj, hjd⟩ := List.mem_map.mp h
    exact ⟨j, List.mem_range.mp hj, hjd⟩

/-- `hKX` for the cut relation of a mask. -/
theorem hKX_of (N : Nat) (m : List Bool) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    ∀ v, Kmask N m c v → UpEdge c v ∨ SrcEdge N c v := by
  intro v hK
  have hd : dataP (fun v => v == c) = true := by
    rcases hc with rfl | rfl | rfl
    · exact dataX0
    · exact dataX1
    · exact dataX2
  exact ext_cut _ hd N m c v (by simp) (by omega) hK

/-- `hKH` for the cut relation of a mask. -/
theorem hKH_of (N : Nat) (m : List Bool) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    ∀ u v, isHelper (guardOf c) u = true → Kmask N m u v → UpEdge u v := by
  intro u v hu hK
  obtain ⟨s0, s1, s2⟩ := starts
  have hr : 10 ≤ u ∧ u < 217 := by
    unfold isHelper at hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
    rcases hc with rfl | rfl | rfl
    · rw [s0] at hu; omega
    · rw [s1] at hu; omega
    · rw [s2] at hu; omega
  have hd : dataP (isHelper (guardOf c)) = true := by
    rcases hc with rfl | rfl | rfl
    · exact dataH0
    · exact dataH1
    · exact dataH2
  rcases ext_cut _ hd N m u v hu (by omega) hK with h | h
  · exact h
  · exfalso
    obtain ⟨j, hj, he⟩ := h
    obtain ⟨e1, e2⟩ := srcEdge_ends N j hj
    rw [he] at e1 e2
    simp only [] at e1 e2
    unfold Src at e1 e2
    rcases Nat.le_total u v with huv | huv
    · rw [Nat.min_eq_left huv] at e1; omega
    · rw [Nat.max_eq_left huv] at e2; omega

/-- D1 of `decode`. -/
theorem D1_of_decode (N : Nat) (e : List Bool) (h : ExteriorDecode.decode N e = true) :
    ExteriorDecode.required0.all (fun d => ExteriorDecode.bitEdge N e d) = true := by
  unfold ExteriorDecode.decode at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.2

/-- **`hreq` for the cut relation of a mask** whose exterior part passes D1. -/
theorem hreq_of (N : Nat) (m : List Bool) (c : Nat) (hc : c < 3)
    (hD1 : ExteriorDecode.required0.all (fun d => ExteriorDecode.bitEdge N (extPart 2697 (extPos N) m) d) = true) :
    ∀ v, reqNbr c v = true → ¬ Kmask N m c v := by
  intro v hr hK
  obtain ⟨p, hp, hl, hb⟩ := hK
  have hmemR : (min c v, max c v) ∈ ExteriorDecode.required0 := by
    unfold reqNbr at hr; exact List.contains_iff_mem.mp hr
  have hdat := List.all_eq_true.mp dataR _ hmemR
  have hlow : decide ((min c v, max c v).1 < 3) = true := by
    simp only [decide_eq_true_eq]; exact Nat.lt_of_le_of_lt (Nat.min_le_left c v) hc
  simp only [hlow, Bool.true_or, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hdat
  obtain ⟨hlit, h2⟩ := hdat
  have hlit' : (min c v, max c v) ∈ extEdgesLit := List.contains_iff_mem.mp hlit
  have h1 : min c v < 285 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_left c v) (Nat.le_max_left c v)) h2
  have hsh : shiftPair N (min c v, max c v) = (min c v, max c v) := by
    unfold shiftPair; simp only []; rw [sh_small N _ h1, sh_small N _ h2]
  have hmemE : (min c v, max c v) ∈ extEdges N := by
    unfold extEdges; exact List.mem_map.mpr ⟨_, hlit', hsh⟩
  have hx := List.idxOf_lt_length_of_mem hmemE
  rw [extEdges_length] at hx
  have hbit := List.all_eq_true.mp hD1 _ hmemR
  unfold ExteriorDecode.bitEdge at hbit
  rw [hsh] at hbit
  unfold extPart at hbit
  rw [bit_ofFn _ _ hx] at hbit
  simp only [] at hbit
  have hpos : extPos N ((extEdges N).idxOf (min c v, max c v)) = p := by
    unfold extPos
    have hx' : (extEdges N).idxOf (min c v, max c v) < (extEdges N).length := by
      rw [extEdges_length]; exact hx
    rw [getD_lt _ _ hx', List.getElem_idxOf hx', ← hl, getD_lt _ _ hp]
    exact List.Nodup.idxOf_getElem (fullLabels_nodup N) p hp
  rw [hpos, hb] at hbit
  exact Bool.false_ne_true hbit

end ConvexUnfolding.SectionI.Fib.MD
