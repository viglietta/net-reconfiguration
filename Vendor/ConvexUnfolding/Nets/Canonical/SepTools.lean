module

public import ConvexUnfolding.Nets.Canonical.X1Flat
public import ConvexUnfolding.Nets.Canonical.DecodeCert
public import ConvexUnfolding.Nets.Assembly.X1Hinge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Rank and bounding-box certificates for flat separation

Generic soundness only: exact adjacent-coordinate comparisons imply rank
monotonicity, rank bounds for the three corners imply actual rational box
separation, and a sequential skip-list check covers every noncandidate face.
Concrete inputs are checked in the subsequent certificate modules.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def coordX (i : Nat) : Rat := (lk 64 ptsC (0, 0) i).1
def coordY (i : Nat) : Rat := (lk 64 ptsC (0, 0) i).2

def adjacentCheck (c : Nat → Rat) (p : Nat × Nat) : Bool := decide (c p.1 < c p.2)

theorem pairwise_of_adjacent (c : Nat → Rat) : ∀ l : List Nat,
    (l.zip l.tail).all (adjacentCheck c) = true → l.Pairwise (fun a b => c a < c b)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, adjacentCheck,
      Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_adjacent c (b :: l) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · have hab := h.1
      have hbz := (List.pairwise_cons.mp ih).1 z hz
      grind

def rankFit (c : Nat → Rat) (order : List (List Nat)) (rank : Nat → Nat) (i : Nat) : Bool :=
  decide (rank i < order.flatten.length) && decide (c i = c (lk 64 order 0 (rank i)))

theorem rank_mono_of_checks (c : Nat → Rat) (order : List (List Nat)) (rank : Nat → Nat)
    (hs : shapeOK order = true)
    (ho : order.flatten.Pairwise (fun a b => c a < c b))
    (hf : ∀ i, i < 1564 → rankFit c order rank i = true) :
    ∀ i j, i < 1564 → j < 1564 → rank i < rank j → c i < c j := by
  intro i j hi hj hij
  have hfi := hf i hi
  have hfj := hf j hj
  simp only [rankFit, Bool.and_eq_true, decide_eq_true_eq] at hfi hfj
  rw [hfi.2, hfj.2, ← flatten_getD order hs, ← flatten_getD order hs,
    getD_lt _ hfi.1, getD_lt _ hfj.1]
  exact List.pairwise_iff_getElem.mp ho _ _ hfi.1 hfj.1 hij

theorem fold_extreme_mem (op : Rat → Rat → Rat)
    (hc : ∀ a b, op a b = a ∨ op a b = b) :
    ∀ (l : List Rat) (a : Rat), l.foldl op a = a ∨ l.foldl op a ∈ l
  | [], a => Or.inl rfl
  | b :: l, a => by
    have ih := fold_extreme_mem op hc l (op a b)
    change l.foldl op (op a b) = a ∨ l.foldl op (op a b) ∈ b :: l
    rcases ih with h | h
    · rw [h]
      rcases hc a b with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h]; simp)
    · exact Or.inr (List.mem_cons_of_mem b h)

theorem maxL_mem (l : List Rat) (h : l ≠ []) : maxL l ∈ l := by
  have hc : ∀ a b : Rat, max a b = a ∨ max a b = b := by
    intro a b; rw [Rat.max_def]; split <;> simp
  rcases fold_extreme_mem max hc l (l.headD 0) with he | hm
  · change l.foldl max (l.headD 0) ∈ l
    rw [he]
    cases l with
    | nil => exact False.elim (h rfl)
    | cons a l => simp
  · exact hm

theorem minL_mem (l : List Rat) (h : l ≠ []) : minL l ∈ l := by
  have hc : ∀ a b : Rat, min a b = a ∨ min a b = b := by
    intro a b; rw [Rat.min_def]; split <;> simp
  rcases fold_extreme_mem min hc l (l.headD 0) with he | hm
  · change l.foldl min (l.headD 0) ∈ l
    rw [he]
    cases l with
    | nil => exact False.elim (h rfl)
    | cons a l => simp
  · exact hm

theorem triangle_axis_gap (c : Nat → Rat) (rank : Nat → Nat)
    (hm : ∀ i j, i < 1564 → j < 1564 → rank i < rank j → c i < c j)
    (f g : Tri) (hi lo : Nat)
    (hf : ∀ i, i ∈ triList f → i < 1564 ∧ rank i ≤ hi)
    (hg : ∀ j, j ∈ triList g → j < 1564 ∧ lo ≤ rank j) (hgap : hi < lo) :
    maxL ((triList f).map c) < minL ((triList g).map c) := by
  have hfn : (triList f).map c ≠ [] := by simp [triList]
  have hgn : (triList g).map c ≠ [] := by simp [triList]
  obtain ⟨i, hi', hei⟩ := List.mem_map.mp (maxL_mem _ hfn)
  obtain ⟨j, hj', hej⟩ := List.mem_map.mp (minL_mem _ hgn)
  rw [← hei, ← hej]
  exact hm i j (hf i hi').1 (hg j hj').1 (by
    have := (hf i hi').2
    have := (hg j hj').2
    omega)

/-- Minimum x rank, maximum x rank, minimum y rank, maximum y rank. -/
abbrev RankBox := Nat × Nat × Nat × Nat

def boxFit (rx ry : Nat → Nat) (f : Tri) (b : RankBox) : Bool :=
  (triList f).all (fun i => decide (i < 1564) && decide (b.1 ≤ rx i) &&
    decide (rx i ≤ b.2.1) && decide (b.2.2.1 ≤ ry i) && decide (ry i ≤ b.2.2.2))

theorem boxFit_sound (rx ry : Nat → Nat) (f : Tri) (b : RankBox)
    (h : boxFit rx ry f b = true) : ∀ i, i ∈ triList f →
    i < 1564 ∧ b.1 ≤ rx i ∧ rx i ≤ b.2.1 ∧ b.2.2.1 ≤ ry i ∧ ry i ≤ b.2.2.2 := by
  intro i hi
  have hc := List.all_eq_true.mp h i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

def sepN (a b : RankBox) : Bool :=
  decide (a.2.1 < b.1) || decide (b.2.1 < a.1) ||
    decide (a.2.2.2 < b.2.2.1) || decide (b.2.2.2 < a.2.2.1)

theorem sepB_of_boxes (rx ry : Nat → Nat)
    (hxm : ∀ i j, i < 1564 → j < 1564 → rx i < rx j → coordX i < coordX j)
    (hym : ∀ i j, i < 1564 → j < 1564 → ry i < ry j → coordY i < coordY j)
    (f g : Nat) (a b : RankBox)
    (hf : boxFit rx ry (lk 64 facesC (0, 0, 0) f) a = true)
    (hg : boxFit rx ry (lk 64 facesC (0, 0, 0) g) b = true)
    (hs : sepN a b = true) : sepB (triL f) (triL g) = true := by
  have hfa := boxFit_sound rx ry _ _ hf
  have hgb := boxFit_sound rx ry _ _ hg
  simp only [sepN, Bool.or_eq_true, decide_eq_true_eq] at hs
  simp only [sepB, Bool.or_eq_true, decide_eq_true_eq, triL, List.map_map,
    Function.comp_def]
  rcases hs with ((h | h) | h) | h
  · exact Or.inl (Or.inl (Or.inl (triangle_axis_gap coordX rx hxm _ _ _ _
      (fun i hi => ⟨(hfa i hi).1, (hfa i hi).2.2.1⟩)
      (fun j hj => ⟨(hgb j hj).1, (hgb j hj).2.1⟩) h)))
  · exact Or.inl (Or.inl (Or.inr (triangle_axis_gap coordX rx hxm _ _ _ _
      (fun i hi => ⟨(hgb i hi).1, (hgb i hi).2.2.1⟩)
      (fun j hj => ⟨(hfa j hj).1, (hfa j hj).2.1⟩) h)))
  · exact Or.inl (Or.inr (triangle_axis_gap coordY ry hym _ _ _ _
      (fun i hi => ⟨(hfa i hi).1, (hfa i hi).2.2.2.2⟩)
      (fun j hj => ⟨(hgb j hj).1, (hgb j hj).2.2.2.1⟩) h))
  · exact Or.inr (triangle_axis_gap coordY ry hym _ _ _ _
      (fun i hi => ⟨(hgb i hi).1, (hgb i hi).2.2.2.2⟩)
      (fun j hj => ⟨(hfa j hj).1, (hfa j hj).2.2.2.1⟩) h)

/-- A sequential pass: pop a matching skip entry; otherwise check a box gap. -/
def sepWalk (g : RankBox) : Nat → List RankBox → List Nat → Bool
  | _, [], _ => true
  | n, b :: bs, skip =>
    if skip.head? = some n then sepWalk g (n + 1) bs skip.tail
    else sepN b g && sepWalk g (n + 1) bs skip

theorem sepWalk_sound (g : RankBox) : ∀ (bs : List RankBox) (n : Nat) (skip : List Nat),
    sepWalk g n bs skip = true → ∀ q, q < bs.length →
      n + q ∈ skip ∨ sepN (bs.getD q (0, 0, 0, 0)) g = true
  | [], _, _, _, q, hq => by simp at hq
  | b :: bs, n, skip, h, q, hq => by
    unfold sepWalk at h
    split at h
    · rename_i he
      cases q with
      | zero =>
        left
        have : n ∈ skip := List.mem_of_mem_head? he
        simpa using this
      | succ q =>
        have ih := sepWalk_sound g bs (n + 1) skip.tail h q (by simp at hq; omega)
        rcases ih with hm | hs
        · left
          have := List.mem_of_mem_tail hm
          simpa [Nat.add_assoc, Nat.add_comm 1 q] using this
        · right
          simpa only [List.getD_cons_succ] using hs
    · simp only [Bool.and_eq_true] at h
      cases q with
      | zero => exact Or.inr h.1
      | succ q =>
        have ih := sepWalk_sound g bs (n + 1) skip h.2 q (by simp at hq; omega)
        rcases ih with hm | hs
        · left; simpa [Nat.add_assoc, Nat.add_comm 1 q] using hm
        · right; simpa only [List.getD_cons_succ] using hs

/-- The sequential finite certificate implies the inherited separation check. -/
theorem sepCheck_of_walk (rx ry : Nat → Nat)
    (hxm : ∀ i j, i < 1564 → j < 1564 → rx i < rx j → coordX i < coordX j)
    (hym : ∀ i j, i < 1564 → j < 1564 → ry i < ry j → coordY i < coordY j)
    (boxes : List (List RankBox)) (hshape : shapeOK boxes = true)
    (hlen : boxes.flatten.length = 1797)
    (hfit : ∀ f, f < 1797 → boxFit rx ry (lk 64 facesC (0, 0, 0) f)
      (lk 64 boxes (0, 0, 0, 0) f) = true)
    (g : Nat) (cs skip : List Nat) (hg : g < 1797)
    (hsafe : skip.all (fun f => bList.contains f || cs.contains f) = true)
    (hwalk : sepWalk (lk 64 boxes (0, 0, 0, 0) g) 0 boxes.flatten skip = true) :
    sepCheck g cs = true := by
  apply List.all_eq_true.mpr
  intro f hf
  have hfl := List.mem_range.mp hf
  have hw := sepWalk_sound _ boxes.flatten 0 skip hwalk f (by rw [hlen]; exact hfl)
  simp only [Nat.zero_add] at hw
  simp only [Bool.or_eq_true]
  rcases hw with hs | hs
  · have hc := List.all_eq_true.mp hsafe f hs
    simp only [Bool.or_eq_true] at hc
    exact Or.inl hc
  · rw [flatten_getD boxes hshape] at hs
    exact Or.inr (sepB_of_boxes rx ry hxm hym f g _ _ (hfit f hfl) (hfit g hg) hs)

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.rank_mono_of_checks
#print axioms ConvexUnfolding.SectionJ.Canonical.sepB_of_boxes
#print axioms ConvexUnfolding.SectionJ.Canonical.sepWalk_sound
#print axioms ConvexUnfolding.SectionJ.Canonical.sepCheck_of_walk
