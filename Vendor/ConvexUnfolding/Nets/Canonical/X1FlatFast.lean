module

public import ConvexUnfolding.Nets.Canonical.X1FlatCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Candidate classification with separated axis gaps

`classifyPair` computes, for each of the twelve candidate axes `±ed`, the minimum of
`±det2 ed (y - x)` over the nine corner pairs `(x, y)`. Since `det2 ed (y - x) = det2 ed y - det2 ed x`,
this minimum is a difference of a minimum and a maximum over the three corners of each triangle
(`minL_pairs_pos`, `minL_pairs_neg`). `candF` computes the axis gaps that way; `classifyRest`
is the rest of `classifyPair` after the candidate list (`classifyPair_rest`, by definition), and
`candCheck1F_eq` proves the candidate check through `candF` equal to `candCheck1`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext

/-! ### Minimum and maximum of a list -/

theorem foldl_min_le (a : Rat) : ∀ (l : List Rat), l.foldl min a ≤ a ∧ ∀ b, b ∈ l → l.foldl min a ≤ b
  | [] => ⟨Rat.le_refl, fun _ h => by cases h⟩
  | c :: l => by
    have ih := foldl_min_le (min a c) l
    have h1 : min a c ≤ a := by rw [Rat.min_def]; split <;> grind
    have h2 : min a c ≤ c := by rw [Rat.min_def]; split <;> grind
    refine ⟨Rat.le_trans ih.1 h1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Rat.le_trans ih.1 h2
    · exact ih.2 b hb

theorem foldl_min_mem (a : Rat) : ∀ (l : List Rat), l.foldl min a = a ∨ l.foldl min a ∈ l
  | [] => Or.inl rfl
  | c :: l => by
    rcases foldl_min_mem (min a c) l with h | h
    · simp only [List.foldl_cons, h]
      rw [Rat.min_def]; split
      · exact Or.inl rfl
      · exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem foldl_max_ge (a : Rat) : ∀ (l : List Rat), a ≤ l.foldl max a ∧ ∀ b, b ∈ l → b ≤ l.foldl max a
  | [] => ⟨Rat.le_refl, fun _ h => by cases h⟩
  | c :: l => by
    have ih := foldl_max_ge (max a c) l
    have h1 : a ≤ max a c := by rw [Rat.max_def]; split <;> grind
    have h2 : c ≤ max a c := by rw [Rat.max_def]; split <;> grind
    refine ⟨Rat.le_trans h1 ih.1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Rat.le_trans h2 ih.1
    · exact ih.2 b hb

theorem foldl_max_mem (a : Rat) : ∀ (l : List Rat), l.foldl max a = a ∨ l.foldl max a ∈ l
  | [] => Or.inl rfl
  | c :: l => by
    rcases foldl_max_mem (max a c) l with h | h
    · simp only [List.foldl_cons, h]
      rw [Rat.max_def]; split
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem minL_le (l : List Rat) (b : Rat) (h : b ∈ l) : minL l ≤ b :=
  (foldl_min_le _ l).2 b h

theorem minL_mem (l : List Rat) (h : l ≠ []) : minL l ∈ l := by
  unfold minL
  cases l with
  | nil => exact absurd rfl h
  | cons c l =>
    rcases foldl_min_mem c (c :: l) with h' | h'
    · simp only [List.headD_cons] at h' ⊢; rw [h']; exact List.mem_cons_self
    · exact h'

theorem le_maxL (l : List Rat) (b : Rat) (h : b ∈ l) : b ≤ maxL l :=
  (foldl_max_ge _ l).2 b h

theorem maxL_mem (l : List Rat) (h : l ≠ []) : maxL l ∈ l := by
  unfold maxL
  cases l with
  | nil => exact absurd rfl h
  | cons c l =>
    rcases foldl_max_mem c (c :: l) with h' | h'
    · simp only [List.headD_cons] at h' ⊢; rw [h']; exact List.mem_cons_self
    · exact h'

/-! ### Axis gaps over corner pairs -/

theorem det2_sub_pt (ed x y : Q2) : det2 ed (sub2 y x) = det2 ed y - det2 ed x := by
  simp only [det2, sub2]
  grind

theorem flatMap_ne_nil (aa bb : List Q2) (e : Q2 → Q2 → Rat) (ha : aa ≠ []) (hb : bb ≠ []) :
    aa.flatMap (fun x => bb.map (fun y => e x y)) ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil aa ha
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil bb hb
  exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩)

theorem mem_pairs (aa bb : List Q2) (e : Q2 → Q2 → Rat) (x y : Q2) (hx : x ∈ aa) (hy : y ∈ bb) :
    e x y ∈ aa.flatMap (fun x => bb.map (fun y => e x y)) :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

theorem minL_pairs_pos (aa bb : List Q2) (e : Q2 → Q2 → Rat) (u v : Q2 → Rat)
    (ha : aa ≠ []) (hb : bb ≠ []) (he : ∀ x y, e x y = u y - v x) :
    minL (aa.flatMap (fun x => bb.map (fun y => e x y))) = minL (bb.map u) - maxL (aa.map v) := by
  apply Rat.le_antisymm
  · obtain ⟨y0, hy0, hy0e⟩ := List.mem_map.mp (minL_mem (bb.map u) (by simpa using hb))
    obtain ⟨x0, hx0, hx0e⟩ := List.mem_map.mp (maxL_mem (aa.map v) (by simpa using ha))
    have hm := minL_le _ _ (mem_pairs aa bb e x0 y0 hx0 hy0)
    rw [he, hy0e, hx0e] at hm
    exact hm
  · obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.mp (minL_mem _ (flatMap_ne_nil aa bb e ha hb))
    obtain ⟨y, hy, hye⟩ := List.mem_map.mp hxy
    rw [← hye, he]
    have h1 := minL_le (bb.map u) (u y) (List.mem_map.mpr ⟨y, hy, rfl⟩)
    have h2 := le_maxL (aa.map v) (v x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    grind

theorem minL_pairs_neg (aa bb : List Q2) (e : Q2 → Q2 → Rat) (u v : Q2 → Rat)
    (ha : aa ≠ []) (hb : bb ≠ []) (he : ∀ x y, e x y = v x - u y) :
    minL (aa.flatMap (fun x => bb.map (fun y => e x y))) = minL (aa.map v) - maxL (bb.map u) := by
  apply Rat.le_antisymm
  · obtain ⟨x0, hx0, hx0e⟩ := List.mem_map.mp (minL_mem (aa.map v) (by simpa using ha))
    obtain ⟨y0, hy0, hy0e⟩ := List.mem_map.mp (maxL_mem (bb.map u) (by simpa using hb))
    have hm := minL_le _ _ (mem_pairs aa bb e x0 y0 hx0 hy0)
    rw [he, hy0e, hx0e] at hm
    exact hm
  · obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.mp (minL_mem _ (flatMap_ne_nil aa bb e ha hb))
    obtain ⟨y, hy, hye⟩ := List.mem_map.mp hxy
    rw [← hye, he]
    have h1 := minL_le (aa.map v) (v x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have h2 := le_maxL (bb.map u) (u y) (List.mem_map.mpr ⟨y, hy, rfl⟩)
    grind

/-! ### The candidate list -/

/-- The candidate axes and gaps of `classifyPair`. -/
def candO (aa bb : List Q2) : List (Q2 × Rat) :=
  [aa, bb].flatMap (fun t => [0,1,2].flatMap (fun k => [(-1 : Rat), 1].map (fun sg =>
    let ed := sub2 (t.getD ((k+1)%3) (0,0)) (t.getD k (0,0))
    (scale2 sg ed, minL (aa.flatMap (fun x => bb.map (fun y => sg*det2 ed (sub2 y x))))))))

/-- The same list, each gap as a difference of a minimum and a maximum. -/
def candF (aa bb : List Q2) : List (Q2 × Rat) :=
  [aa, bb].flatMap (fun t => [0,1,2].flatMap (fun k =>
    let ed := sub2 (t.getD ((k+1)%3) (0,0)) (t.getD k (0,0))
    let da := aa.map (det2 ed)
    let db := bb.map (det2 ed)
    [(scale2 (-1) ed, minL da - maxL db), (scale2 1 ed, minL db - maxL da)]))

theorem candF_eq (aa bb : List Q2) (ha : aa ≠ []) (hb : bb ≠ []) : candO aa bb = candF aa bb := by
  unfold candO candF
  congr 1
  funext t
  congr 1
  funext k
  simp only [List.map_cons, List.map_nil]
  generalize sub2 (t.getD ((k+1)%3) (0,0)) (t.getD k (0,0)) = ed
  rw [minL_pairs_neg aa bb _ (det2 ed) (det2 ed) ha hb (fun x y => by rw [det2_sub_pt]; grind),
    minL_pairs_pos aa bb _ (det2 ed) (det2 ed) ha hb (fun x y => by rw [det2_sub_pt]; grind)]

/-! ### The classification after the candidate list -/

/-- `classifyPair` with its candidate list as an argument. -/
def classifyRest (aa bb : List Q2) (cand : List (Q2 × Rat)) : Contact :=
  let boxGap := fun (c : Q2 → Rat) =>
    max (minL (bb.map c)-maxL (aa.map c)) (minL (aa.map c)-maxL (bb.map c))
  if 0<boxGap Prod.fst ∨ 0<boxGap Prod.snd then .disjoint else
  if cand.any (fun c => decide (0<c.2)) then .disjoint else
  let axes := (cand.filter (fun c => decide (c.2=0))).map Prod.fst
  if axes.isEmpty then .overlap else
  let vs := interVerts aa bb
  let common := (aa.filter (fun p => bb.contains p)).eraseDups
  if vs.length=1 then
    let p := vs.headD (0,0)
    if common.contains p then .point (axes.map (fun q => (aa.idxOf p, bb.idxOf p, q))) else .unexpected
  else if 2≤vs.length then
    let p := minQ2 vs
    let r := maxQ2 vs
    if common.length=2 ∧ common.contains p ∧ common.contains r ∧ vs.all (fun z => decide (det2 (sub2 r p) (sub2 z p)=0)) then
      match axes.find? (fun q => decide (det2 q (sub2 r p)=0)) with
      | some q => .edge [(aa.idxOf p, bb.idxOf p, q), (aa.idxOf r, bb.idxOf r, q)]
      | none => .unexpected
    else .unexpected
  else .unexpected

theorem classifyPair_rest (aa bb : List Q2) : classifyPair aa bb = classifyRest aa bb (candO aa bb) :=
  rfl

def classifyPairF (aa bb : List Q2) : Contact :=
  if aa.isEmpty || bb.isEmpty then classifyPair aa bb else classifyRest aa bb (candF aa bb)

theorem classifyPairF_eq : classifyPairF = classifyPair := by
  funext aa bb
  unfold classifyPairF
  split
  · rfl
  · rename_i h
    simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at h
    rw [classifyPair_rest, candF_eq aa bb h.1 h.2]

def candCheck1F (c : Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) : Bool :=
  contactEqB (classifyPairF (triL c.2.1) (triL c.1)) (expectC (triL c.2.1) (triL c.1) c.2.2.1 c.2.2.2)

theorem candCheck1F_eq : candCheck1F = candCheck1 := by
  funext c
  simp only [candCheck1F, candCheck1, classifyPairF_eq]

end ConvexUnfolding.SectionI.CanB
