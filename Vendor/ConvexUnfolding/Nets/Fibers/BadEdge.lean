module

public import ConvexUnfolding.Nets.Fibers.CutBadBlock

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# H2'(b): the bits of a bad block retain the five hinge edges of the doublet

For a padded instance with `N = 3·T'` sources, the source word of a mask is
`SW N m = srcPart (3N) (srcPos N) m` (label `3i+k`: rung `P_i A_i`, spokes `X_0 A_i`, `X_1 A_i`).
A bad block `t` (`DoubletClassification.badBlock s`) has the doublet `U = A_k`, `L = A_{k+1}` with
`k = kOf s t` (`3t` for `s = true`, `3t+1` for `s = false`) and root `X_r`, `r = rOf s`
(`0`, resp. `1`); these are the parameters of `CB.cutCore_badBlock`.

Proved (every `T'`, every block `t < T'`):
* `srcBit_of_Kmask`, `not_Kmask_of_bit`: a source label `srcEdge j` is cut in `Kmask N m` iff
  bit `j` of the source word is `false` (the direction used: a retained bit gives `¬ Kmask`); this is
  the bit part of `MC.src_cut_padj`;
* `srcEdge_rung`, `srcEdge_x0`, `srcEdge_x1`: the labels of the three source edges of `A_i`;
* `bit_block`: the bits of a 9-bit block;
* `badBlock_retained` (**the five edges are retained**): for every `z ∈ {U, L}`, every
  counterclockwise neighbour `w ∈ DS.nbS N z` outside `{U, L}`, other than the cut edge `U → X_r`,
  the label `zw` is not cut: `¬ Kmask N m z w`. These are `U P_U`, `U X_{1−r}`, `L X_0`, `L X_1` and
  (when it exists) `L A_{k+2}`. For `s = false` the last one is the rung of the next block; its bit is
  the hypothesis `hnext`, which `next_rung_retained` derives from the lifted owner word
  (`DoubletClassification.pinned_bits`).
* `badBlock_retained_owner`: the same with `hnext` discharged from `ThreeRootCut` and the lifted owner
  word.

The gluing across retained labels is `ConvexUnfolding.Nets.Fibers.Retain`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.BE

open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.SourcePatchLabels ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionG.DoubletClassification ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Fib.MC ConvexUnfolding.CountingSimplePadding

/-- The source word of a mask (the interface's `srcOf`). -/
def SW (N : Nat) (m : List Bool) : List Bool := srcPart (3*N) (srcPos N) m

/-- A cut source label has bit `false` in the source word. -/
theorem srcBit_of_Kmask (N : Nat) (m : List Bool) (u v j : Nat) (hj : j < 3*N)
    (he : srcEdge j = (min u v, max u v)) (hK : Kmask N m u v) : bit (SW N m) j = false := by
  obtain ⟨p, hp, hl, hb⟩ := hK
  have hpos : srcPos N j = p := by
    unfold srcPos
    rw [he, ← hl, getD_lt _ _ hp]
    exact List.Nodup.idxOf_getElem (fullLabels_nodup N) p hp
  unfold SW srcPart
  rw [bit_ofFn _ j hj]; simp only []; rw [hpos]; exact hb

/-- **A retained source bit gives an uncut label.** -/
theorem not_Kmask_of_bit (N : Nat) (m : List Bool) (u v j : Nat) (hj : j < 3*N)
    (he : srcEdge j = (min u v, max u v)) (hb : bit (SW N m) j = true) : ¬ Kmask N m u v := by
  intro hK
  rw [srcBit_of_Kmask N m u v j hj he hK] at hb
  cases hb

theorem srcEdge_rung (i : Nat) : srcEdge (3*i) = (DS.prevS (285+i), 285+i) := by
  unfold srcEdge primEnds
  rw [show 3*i/3 = i by omega, show 3*i%3 = 0 by omega]
  simp only [ite_true]
  rw [act_lt (3+i) (by omega), show 282 + (3+i) = 285+i by omega]
  unfold DS.prevS
  by_cases h : i = 0
  · subst h; rw [act_small 2 (by decide)]; rfl
  · rw [act_lt (2+i) (by omega)]
    simp only [show ¬ (285 + i = 285) by omega, ↓reduceIte]
    rw [show 282 + (2+i) = 285 + i - 1 by omega]

theorem srcEdge_x0 (i : Nat) : srcEdge (3*i+1) = (0, 285+i) := by
  unfold srcEdge primEnds
  rw [show (3*i+1)/3 = i by omega, show (3*i+1)%3 = 1 by omega]
  simp only [show ¬ ((1:Nat) = 0) by decide, ite_false, ite_true]
  rw [act_small 0 (by decide), act_lt (3+i) (by omega), show 282 + (3+i) = 285+i by omega]

theorem srcEdge_x1 (i : Nat) : srcEdge (3*i+2) = (1, 285+i) := by
  unfold srcEdge primEnds
  rw [show (3*i+2)/3 = i by omega, show (3*i+2)%3 = 2 by omega]
  simp only [show ¬ ((2:Nat) = 0) by decide, show ¬ ((2:Nat) = 1) by decide, ite_false]
  rw [act_small 1 (by decide), act_lt (3+i) (by omega), show 282 + (3+i) = 285+i by omega]

theorem pair_lo (a b : Nat) (h : b < a) : (b, a) = (min a b, max a b) := by
  rw [Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h)]

theorem pair_hi (a b : Nat) (h : a < b) : (a, b) = (min a b, max a b) := by
  rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]

theorem prevS_lt (k : Nat) : DS.prevS (285+k) < 285+k := by
  unfold DS.prevS; split <;> omega

/-- The bits of a 9-bit block. -/
theorem bit_block (S : List Bool) (t j : Nat) (hj : j < 9) (B : List Bool)
    (hb : (S.drop (9*t)).take 9 = B) : bit S (9*t+j) = B.getD j false := by
  rw [← hb, ← bit_drop]
  unfold bit
  simp [List.getD_eq_getElem?_getD, hj]

/-- Rung `A_{i-1} A_i` (`X_2 A_0` for `i = 0`) is uncut when its bit is retained. -/
theorem rung_ok (N : Nat) (m : List Bool) (i : Nat) (hi : i < N) (hb : bit (SW N m) (3*i) = true) :
    ¬ Kmask N m (285+i) (DS.prevS (285+i)) :=
  not_Kmask_of_bit N m _ _ (3*i) (by omega) (by rw [srcEdge_rung]; exact pair_lo _ _ (prevS_lt i)) hb

theorem rung_ok' (N : Nat) (m : List Bool) (i : Nat) (hi : i + 1 < N) (hb : bit (SW N m) (3*(i+1)) = true) :
    ¬ Kmask N m (285+i) (285+i+1) := by
  have h := rung_ok N m (i+1) hi hb
  have e : DS.prevS (285+(i+1)) = 285+i := by unfold DS.prevS; split <;> omega
  rw [e, show 285+(i+1) = 285+i+1 by omega] at h
  exact fun hK => h (Kmask_symm N m _ _ hK)

theorem x0_ok (N : Nat) (m : List Bool) (i : Nat) (hi : i < N) (hb : bit (SW N m) (3*i+1) = true) :
    ¬ Kmask N m (285+i) 0 :=
  not_Kmask_of_bit N m _ _ (3*i+1) (by omega) (by rw [srcEdge_x0]; exact pair_lo _ _ (by omega)) hb

theorem x1_ok (N : Nat) (m : List Bool) (i : Nat) (hi : i < N) (hb : bit (SW N m) (3*i+2) = true) :
    ¬ Kmask N m (285+i) 1 :=
  not_Kmask_of_bit N m _ _ (3*i+2) (by omega) (by rw [srcEdge_x1]; exact pair_lo _ _ (by omega)) hb

/-- Source index of `U` in bad block `t`. -/
def kOf (s : Bool) (t : Nat) : Nat := if s then 3*t else 3*t+1

/-- The root `X_r` of the doublet of bad block `t`. -/
def rOf (s : Bool) : Nat := if s then 0 else 1

theorem kOf_rOf (s : Bool) (t : Nat) :
    (s = true ∧ kOf s t = 3*t ∧ rOf s = 0) ∨ (s = false ∧ kOf s t = 3*t+1 ∧ rOf s = 1) := by
  cases s
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩

theorem nbS_int (N k : Nat) (hk : k + 1 < N) : DS.nbS N (285+k) = [DS.prevS (285+k), 0, 285+k+1, 1] := by
  unfold DS.nbS; simp only [show 285 + k + 1 < 285 + N by omega, ↓reduceIte]

theorem nbS_last (N k : Nat) (hk : k + 1 = N) : DS.nbS N (285+k) = [DS.prevS (285+k), 0, 1] := by
  unfold DS.nbS; simp only [show ¬ (285 + k + 1 < 285 + N) by omega, ↓reduceIte]

theorem prevS_succ (k : Nat) : DS.prevS (285+k+1) = 285+k := by
  unfold DS.prevS; split <;> omega

/-- **The five hinge edges of a bad block are retained.** -/
theorem badBlock_retained (T' t : Nat) (ht : t < T') (m : List Bool) (s : Bool)
    (hb : ((SW (3*T') m).drop (9*t)).take 9 = badBlock s)
    (hnext : s = false → t + 1 < T' → bit (SW (3*T') m) (9*(t+1)) = true) :
    ∀ z ∈ [285 + kOf s t, 285 + kOf s t + 1], ∀ w ∈ DS.nbS (3*T') z,
      w ∉ [285 + kOf s t, 285 + kOf s t + 1] → ¬(z = 285 + kOf s t ∧ w = rOf s) →
      ¬ Kmask (3*T') m z w := by
  intro z hz w hw hwS hzw
  have B : ∀ j, j < 9 → bit (SW (3*T') m) (9*t+j) = (badBlock s).getD j false :=
    fun j hj => bit_block _ t j hj _ hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hwS
  cases s
  · -- `s = false`: `U = A_{3t+1}`, `L = A_{3t+2}`, root `X_1`
    simp only [kOf, rOf, Bool.false_eq_true, ite_false] at hz hwS hzw
    rcases hz with rfl | rfl
    · rw [nbS_int _ _ (by omega)] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact rung_ok _ m _ (by omega) (by rw [show 3*(3*t+1) = 9*t+3 by omega, B 3 (by omega)]; rfl)
      · exact x0_ok _ m _ (by omega) (by rw [show 3*(3*t+1)+1 = 9*t+4 by omega, B 4 (by omega)]; rfl)
      · exact absurd (Or.inr rfl) hwS
      · exact absurd ⟨rfl, rfl⟩ hzw
    · by_cases hlast : t + 1 < T'
      · rw [show 285 + (3*t+1) + 1 = 285 + (3*t+2) by omega, nbS_int _ _ (by omega)] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · rw [show 285 + (3*t+2) = 285 + (3*t+1) + 1 by omega, prevS_succ] at hwS; exact absurd (Or.inl rfl) hwS
        · rw [show 285 + (3*t+1) + 1 = 285 + (3*t+2) by omega]
          exact x0_ok _ m _ (by omega) (by rw [show 3*(3*t+2)+1 = 9*t+7 by omega, B 7 (by omega)]; rfl)
        · rw [show 285 + (3*t+1) + 1 = 285 + (3*t+2) by omega]
          exact rung_ok' _ m _ (by omega) (by rw [show 3*(3*t+2+1) = 9*(t+1) by omega]; exact hnext rfl hlast)
        · rw [show 285 + (3*t+1) + 1 = 285 + (3*t+2) by omega]
          exact x1_ok _ m _ (by omega) (by rw [show 3*(3*t+2)+2 = 9*t+8 by omega, B 8 (by omega)]; rfl)
      · rw [show 285 + (3*t+1) + 1 = 285 + (3*t+2) by omega, nbS_last _ _ (by omega)] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · rw [show 285 + (3*t+2) = 285 + (3*t+1) + 1 by omega, prevS_succ] at hwS; exact absurd (Or.inl rfl) hwS
        · rw [show 285 + (3*t+1) + 1 = 285 + (3*t+2) by omega]
          exact x0_ok _ m _ (by omega) (by rw [show 3*(3*t+2)+1 = 9*t+7 by omega, B 7 (by omega)]; rfl)
        · rw [show 285 + (3*t+1) + 1 = 285 + (3*t+2) by omega]
          exact x1_ok _ m _ (by omega) (by rw [show 3*(3*t+2)+2 = 9*t+8 by omega, B 8 (by omega)]; rfl)
  · -- `s = true`: `U = A_{3t}`, `L = A_{3t+1}`, root `X_0`
    simp only [kOf, rOf, ite_true] at hz hwS hzw
    rcases hz with rfl | rfl
    · rw [nbS_int _ _ (by omega)] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact rung_ok _ m _ (by omega) (by rw [show 3*(3*t) = 9*t+0 by omega, B 0 (by omega)]; rfl)
      · exact absurd ⟨rfl, rfl⟩ hzw
      · exact absurd (Or.inr rfl) hwS
      · exact x1_ok _ m _ (by omega) (by rw [show 3*(3*t)+2 = 9*t+2 by omega, B 2 (by omega)]; rfl)
    · rw [show 285 + 3*t + 1 = 285 + (3*t+1) by omega, nbS_int _ _ (by omega)] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rw [show 285 + (3*t+1) = 285 + 3*t + 1 by omega, prevS_succ] at hwS; exact absurd (Or.inl rfl) hwS
      · rw [show 285 + 3*t + 1 = 285 + (3*t+1) by omega]
        exact x0_ok _ m _ (by omega) (by rw [show 3*(3*t+1)+1 = 9*t+4 by omega, B 4 (by omega)]; rfl)
      · rw [show 285 + 3*t + 1 = 285 + (3*t+1) by omega]
        exact rung_ok' _ m _ (by omega) (by rw [show 3*(3*t+1+1) = 9*t+6 by omega, B 6 (by omega)]; rfl)
      · rw [show 285 + 3*t + 1 = 285 + (3*t+1) by omega]
        exact x1_ok _ m _ (by omega) (by rw [show 3*(3*t+1)+2 = 9*t+5 by omega, B 5 (by omega)]; rfl)

/-- The rung of every block is retained under the lifted owner word (`pinned_bits`, position `0`). -/
theorem next_rung_retained (ss S : List Bool) (h3 : ThreeRootCut (3*ss.length) S)
    (ho : IsOwnerWord (3*ss.length) S (CountingPadding.owners (liftBits ss))) (t : Nat)
    (ht : t + 1 < ss.length) : bit S (9*(t+1)) = true := by
  have h := pinned_bits ss S h3 ho (t+1) ht 0 (by omega) (by unfold pinnedPos; split <;> rfl)
  simpa using h

/-- **The five hinge edges of a bad block are retained**, from the lifted owner word. -/
theorem badBlock_retained_owner (ss : List Bool) (m : List Bool)
    (h3 : ThreeRootCut (3*ss.length) (SW (3*ss.length) m))
    (ho : IsOwnerWord (3*ss.length) (SW (3*ss.length) m) (CountingPadding.owners (liftBits ss)))
    (t : Nat) (ht : t < ss.length)
    (hb : ((SW (3*ss.length) m).drop (9*t)).take 9 = badBlock (ss.getD t false)) :
    ∀ z ∈ [285 + kOf (ss.getD t false) t, 285 + kOf (ss.getD t false) t + 1],
      ∀ w ∈ DS.nbS (3*ss.length) z,
      w ∉ [285 + kOf (ss.getD t false) t, 285 + kOf (ss.getD t false) t + 1] →
      ¬(z = 285 + kOf (ss.getD t false) t ∧ w = rOf (ss.getD t false)) →
      ¬ Kmask (3*ss.length) m z w :=
  badBlock_retained ss.length t ht m _ hb (fun _ h => next_rung_retained ss _ h3 ho t h)

end ConvexUnfolding.SectionI.Fib.BE
