module

public import ConvexUnfolding.Nets.Fibers.Lemma43Rev
public import ConvexUnfolding.Nets.Exterior.ExteriorMesh

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The cut relation of a mask, and Lemma 3.6.2 on mesh labels

**`K_m`.** For a mask `m` in the sorted label order of the actual mesh with `N` sources
(`ExteriorMesh.fullLabels N`, the order of `layoutOf x` / `MaskAdapter`), `Kmask N m u v` says that
the label `(min u v, max u v)` is a genuine edge label at some position `p` and the bit of `m` at
`p` is `0` (cut). `SrcEdge N u v` says that the label is a source-internal label
`ExteriorMesh.srcEdge j`, `j < 3N` (sources `A_i = 285 + i`, label map
`SourcePatchLabels.act`).

Proved (every `N`):
* `Kmask_symm`;
* `src_cut_padj`: a cut source label is a cut edge `PAdj` of the source-patch model for
  the source word `srcPart (3N) (srcPos N) m` (the interface's `srcOf`), with endpoints mapped by
  `act` (uses that `fullLabels N` is strictly sorted, hence duplicate-free);
* `cut_at_source`: every cut label at a source vertex is a source label (exterior labels avoid the
  source range, `sh`);
* `owner_of_cut` (**Lemma 3.6.2 on mesh labels**): under `ThreeRootCut` and `IsOwnerWord` of the
  source word, the two ends of a cut source label have the same owner `ownM o`
  (`ownM o v = v` for `v < 285`, `o[v − 285]` for a source);
* `hXsrc_of`, `hS_of`: the hypotheses `hXsrc` and `hS` of `L43.lemma43_mesh` /
  `L43R.lemma43_mesh_rev` for `K = Kmask N m`, `Src v = (285 ≤ v < 285+N)`, `own = ownM o`,
  `SrcEdge = SrcEdge N`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.MC

open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.SourcePatchLabels ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

/-- The cut relation of a mask in sorted label order. -/
def Kmask (N : Nat) (m : List Bool) (u v : Nat) : Prop :=
  ∃ p, p < (fullLabels N).length ∧ (fullLabels N).getD p (0,0) = (min u v, max u v) ∧ bit m p = false

/-- `uv` is a source-internal label. -/
def SrcEdge (N : Nat) (u v : Nat) : Prop := ∃ j, j < 3*N ∧ srcEdge j = (min u v, max u v)

/-- Owner of a mesh vertex: roots and fixed vertices are their own owner, `A_i = 285+i` has `o[i]`. -/
def ownM (o : List Nat) (v : Nat) : Nat := if v < 285 then v else o.getD (v - 285) 0

/-- Source vertices. -/
def Src (N : Nat) (v : Nat) : Prop := 285 ≤ v ∧ v < 285 + N

theorem Kmask_symm (N : Nat) (m : List Bool) (u v : Nat) (h : Kmask N m u v) : Kmask N m v u := by
  obtain ⟨p, hp, hl, hb⟩ := h
  exact ⟨p, hp, by rw [hl, Nat.min_comm, Nat.max_comm], hb⟩

theorem fullLabels_nodup (N : Nat) : (fullLabels N).Nodup := by
  have h := fullLabels_sorted N
  refine List.Pairwise.imp ?_ h
  intro a b hab heq
  subst heq
  unfold lexLt at hab
  simp at hab

theorem act_lt (a : Nat) (ha : 3 ≤ a) : act a = 282 + a := by
  unfold act; split <;> omega

theorem act_small (a : Nat) (ha : a < 3) : act a = a := by
  unfold act; split <;> omega

/-- `ownM` agrees with the `ownerLabel` through `act`. -/
theorem ownM_act (o : List Nat) (a : Nat) : ownM o (act a) = ownerLabel o a := by
  unfold ownM ownerLabel act
  by_cases ha : a < 3
  · simp only [ha, ite_true]; split <;> omega
  · simp only [ha, ite_false]
    have : ¬ (282 + a < 285) := by omega
    simp only [this, ite_false]
    rw [show 282 + a - 285 = a - 3 from by omega]

/-- Endpoints of a source label are roots or sources; the larger one is a source. -/
theorem srcEdge_ends (N j : Nat) (hj : j < 3*N) :
    ((srcEdge j).1 < 3 ∨ Src N (srcEdge j).1) ∧ Src N (srcEdge j).2 := by
  have hi : j/3 < N := by omega
  have hk : j%3 < 3 := Nat.mod_lt _ (by decide)
  unfold srcEdge primEnds Src
  generalize j/3 = i at hi
  generalize j%3 = k at hk
  by_cases k0 : k = 0
  · simp only [k0, ite_true]
    rw [act_lt (3+i) (by omega)]
    by_cases i0 : i = 0
    · subst i0; rw [act_small 2 (by decide)]; omega
    · rw [act_lt (2+i) (by omega)]; omega
  · by_cases k1 : k = 1
    · simp only [k1]; simp only [show ¬(1 = 0) from by decide, ite_false, ite_true]
      rw [act_small 0 (by decide), act_lt (3+i) (by omega)]; omega
    · simp only [k0, k1, ite_false]
      rw [act_small 1 (by decide), act_lt (3+i) (by omega)]; omega

theorem getD_lt (l : List (Nat × Nat)) (p : Nat) (hp : p < l.length) : l.getD p (0,0) = l[p] := by
  simp [List.getD_eq_getElem?_getD, hp]

/-- **A cut source label is a cut edge of the source-patch model.** -/
theorem src_cut_padj (N : Nat) (m : List Bool) (u v : Nat) (hK : Kmask N m u v) (hE : SrcEdge N u v) :
    ∃ a b, PAdj N (srcPart (3*N) (srcPos N) m) a b ∧ act a = min u v ∧ act b = max u v := by
  obtain ⟨p, hp, hl, hb⟩ := hK
  obtain ⟨j, hj, he⟩ := hE
  have hpos : srcPos N j = p := by
    unfold srcPos
    rw [he, ← hl, getD_lt _ _ hp]
    exact List.Nodup.idxOf_getElem (fullLabels_nodup N) p hp
  have hbit : bit (srcPart (3*N) (srcPos N) m) j = false := by
    unfold srcPart
    rw [bit_ofFn _ j hj]; simp only []; rw [hpos]; exact hb
  refine ⟨(primEnds (j/3) (j%3)).1, (primEnds (j/3) (j%3)).2,
    ⟨j/3, j%3, by omega, Nat.mod_lt _ (by decide), ?_, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · rw [Nat.div_add_mod]; exact hbit
  · have := congrArg Prod.fst he; unfold srcEdge at this; exact this
  · have := congrArg Prod.snd he; unfold srcEdge at this; exact this

/-- Exterior labels avoid the source range. -/
theorem sh_not_src (N a : Nat) : ¬ Src N (sh N a) := by
  unfold Src sh ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift; split <;> omega

/-- **Every cut label at a source vertex is a source label.** -/
theorem cut_at_source (N : Nat) (m : List Bool) (u v : Nat) (hK : Kmask N m u v)
    (hu : Src N u ∨ Src N v) : SrcEdge N u v := by
  obtain ⟨p, hp, hl, _⟩ := hK
  have hmem : (min u v, max u v) ∈ extEdges N ++ srcEdges N := by
    rw [← hl, getD_lt _ _ hp]
    exact (fullLabels_perm N).mem_iff.mp (List.getElem_mem hp)
  rcases List.mem_append.mp hmem with h | h
  · exfalso
    unfold extEdges at h
    obtain ⟨d, _, hd⟩ := List.mem_map.mp h
    unfold shiftPair at hd
    have h1 := congrArg Prod.fst hd
    have h2 := congrArg Prod.snd hd
    simp only [] at h1 h2
    have n1 := sh_not_src N d.1
    have n2 := sh_not_src N d.2
    rw [h1] at n1; rw [h2] at n2
    unfold Src at n1 n2 hu
    rcases Nat.le_total u v with huv | huv
    · rw [Nat.min_eq_left huv] at n1; rw [Nat.max_eq_right huv] at n2; omega
    · rw [Nat.min_eq_right huv] at n1; rw [Nat.max_eq_left huv] at n2; omega
  · unfold srcEdges at h
    obtain ⟨j, hj, hjd⟩ := List.mem_map.mp h
    exact ⟨j, List.mem_range.mp hj, hjd⟩

/-- **Lemma 3.6.2 on mesh labels.** -/
theorem owner_of_cut (N : Nat) (m : List Bool) (o : List Nat)
    (h : ThreeRootCut N (srcPart (3*N) (srcPos N) m)) (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o)
    (u v : Nat) (hK : Kmask N m u v) (hE : SrcEdge N u v) : ownM o u = ownM o v := by
  obtain ⟨a, b, hab, ha, hb⟩ := src_cut_padj N m u v hK hE
  have hown := cut_respects_owner h ho hab
  rw [← ownM_act, ← ownM_act, ha, hb] at hown
  rcases Nat.le_total u v with huv | huv
  · rw [Nat.min_eq_left huv, Nat.max_eq_right huv] at hown; exact hown
  · rw [Nat.min_eq_right huv, Nat.max_eq_left huv] at hown; exact hown.symm

/-- Ends of a source label: a non-source end is below `3`. -/
theorem srcEdge_nonsrc (N u v : Nat) (hE : SrcEdge N u v) (hv : ¬ Src N v) : v < 3 := by
  obtain ⟨j, hj, he⟩ := hE
  obtain ⟨h1, h2⟩ := srcEdge_ends N j hj
  rw [he] at h1 h2
  simp only [] at h1 h2
  rcases Nat.le_total u v with huv | huv
  · rw [Nat.max_eq_right huv] at h2; exact absurd h2 hv
  · rw [Nat.min_eq_right huv] at h1
    rcases h1 with h | h
    · exact h
    · exact absurd h hv

/-- `hXsrc` of Lemma 4.3 for `Kmask`. -/
theorem hXsrc_of (N : Nat) (m : List Bool) (o : List Nat)
    (h : ThreeRootCut N (srcPart (3*N) (srcPos N) m)) (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o)
    (c : Nat) (hc : c < 3) :
    ∀ v, Kmask N m c v → SrcEdge N c v → Src N v ∧ ownM o v = c := by
  intro v hK hE
  have hown := owner_of_cut N m o h ho c v hK hE
  have hcs : ¬ Src N c := by unfold Src; omega
  have hv : Src N v := by
    refine Classical.byContradiction fun hv => ?_
    obtain ⟨j, hj, he⟩ := hE
    obtain ⟨_, h2⟩ := srcEdge_ends N j hj
    rw [he] at h2
    simp only [] at h2
    rcases Nat.le_total c v with hcv | hcv
    · rw [Nat.max_eq_right hcv] at h2; exact hv h2
    · rw [Nat.max_eq_left hcv] at h2; exact hcs h2
  refine ⟨hv, ?_⟩
  rw [← hown]; unfold ownM; simp only [show c < 285 from by omega, ite_true]

/-- `hS` of Lemma 4.3 for `Kmask`. -/
theorem hS_of (N : Nat) (m : List Bool) (o : List Nat)
    (h : ThreeRootCut N (srcPart (3*N) (srcPos N) m)) (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o)
    (c : Nat) :
    ∀ u v, Src N u → ownM o u = c → Kmask N m u v → (Src N v ∧ ownM o v = c) ∨ v = c := by
  intro u v hu hou hK
  have hE := cut_at_source N m u v hK (Or.inl hu)
  have hown := owner_of_cut N m o h ho u v hK hE
  by_cases hv : Src N v
  · exact Or.inl ⟨hv, by rw [← hown, hou]⟩
  · have hv3 := srcEdge_nonsrc N u v hE hv
    right
    rw [← hou, hown]; unfold ownM; simp only [show v < 285 from by omega, ite_true]

end ConvexUnfolding.SectionI.Fib.MC
