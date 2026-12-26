module

public import ConvexUnfolding.Nets.Exterior.ExteriorDecode

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The relaxation sweeps of `treeParts` always stabilise

This module proves that
the stability test never fails:

* `labels_stable`: for every `n` and every list `es` of pairs with both endpoints `< n`,
  `stableB es (labels n es) = true`;
* `labels_stable_1797`: the instance `n = 1797` used by `decode`.

Also proved (used by the union-find comparison): `labels_le` (every label is at most its
vertex), `labels_lt` (labels of vertices `< n` are `< n`).

Method: after `k` sweeps, a vertex `w` reachable from `v` in at most `k` steps has label
`≤ v` (`flow`); a vertex reachable at all is reachable in at most `n - 1` steps, since the
`k`-step reachable sets inside `range n` grow strictly until they stop growing (`rk_bound`,
a counting argument, no path lists). Nothing about the Python code is assumed.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.ExteriorTest.LabelStable

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (iteT iteF)

/-! ### Monotonicity of a sweep -/

theorem relax_length (lab : List Nat) (p : Nat × Nat) : (relax lab p).length=lab.length := by
  unfold relax; simp

theorem foldl_relax_length : ∀ (ps : List (Nat × Nat)) (lab : List Nat),
    (ps.foldl relax lab).length=lab.length
  | [], _ => rfl
  | p::ps, lab => by simp only [List.foldl_cons]; rw [foldl_relax_length ps, relax_length]

theorem sweeps_length (es : List (Nat × Nat)) : ∀ (k : Nat) (lab : List Nat),
    (sweeps es k lab).length=lab.length
  | 0, _ => rfl
  | k+1, lab => by simp only [sweeps]; rw [sweeps_length es k, sweep, foldl_relax_length]

theorem relax_mono (lab : List Nat) (p : Nat × Nat) (q : Nat) : labAt (relax lab p) q≤labAt lab q := by
  unfold relax
  simp only
  rw [labAt_set, labAt_set]
  simp only [List.length_set]
  split
  · next h => rw [h.1]; exact Nat.min_le_right _ _
  · split
    · next h => rw [h.1]; exact Nat.min_le_left _ _
    · exact Nat.le_refl _

theorem relax_at (lab : List Nat) (p : Nat × Nat) (h1 : p.1<lab.length) (h2 : p.2<lab.length) :
    labAt (relax lab p) p.1=min (labAt lab p.1) (labAt lab p.2) ∧
    labAt (relax lab p) p.2=min (labAt lab p.1) (labAt lab p.2) := by
  unfold relax
  simp only
  rw [labAt_set, labAt_set, labAt_set, labAt_set]
  simp only [List.length_set]
  by_cases hq : p.1=p.2
  · simp [hq, h2]
  · simp [hq, h1, h2]

/-- After relaxing a pair whose ends are in range, both ends carry the smaller old label. -/
theorem relax_ends (lab : List Nat) (p : Nat × Nat) (h1 : p.1<lab.length) (h2 : p.2<lab.length) :
    labAt (relax lab p) p.1≤labAt lab p.2 ∧ labAt (relax lab p) p.2≤labAt lab p.1 := by
  obtain ⟨e1, e2⟩ := relax_at lab p h1 h2
  rw [e1, e2]
  exact ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

theorem foldl_relax_mono : ∀ (ps : List (Nat × Nat)) (lab : List Nat) (q : Nat),
    labAt (ps.foldl relax lab) q≤labAt lab q
  | [], _, _ => Nat.le_refl _
  | p::ps, lab, q => by
    simp only [List.foldl_cons]
    exact Nat.le_trans (foldl_relax_mono ps _ q) (relax_mono lab p q)

theorem sweep_mono (es : List (Nat × Nat)) (lab : List Nat) (q : Nat) :
    labAt (sweep es lab) q≤labAt lab q := foldl_relax_mono es lab q

/-- One sweep: for every listed pair in range, each end ends with a label at most the
other end's label before the sweep. -/
theorem sweep_pair (es : List (Nat × Nat)) (lab : List Nat) (p : Nat × Nat) (hp : p∈es)
    (h1 : p.1<lab.length) (h2 : p.2<lab.length) :
    labAt (sweep es lab) p.1≤labAt lab p.2 ∧ labAt (sweep es lab) p.2≤labAt lab p.1 := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
  unfold sweep
  rw [List.foldl_append, List.foldl_cons]
  have hl : (s.foldl relax lab).length=lab.length := foldl_relax_length s lab
  have he := relax_ends (s.foldl relax lab) p (by omega) (by omega)
  have m1 := foldl_relax_mono t (relax (s.foldl relax lab) p) p.1
  have m2 := foldl_relax_mono t (relax (s.foldl relax lab) p) p.2
  have m3 := foldl_relax_mono s lab p.1
  have m4 := foldl_relax_mono s lab p.2
  omega

theorem sweeps_succ' (es : List (Nat × Nat)) : ∀ (k : Nat) (lab : List Nat),
    sweeps es (k+1) lab=sweep es (sweeps es k lab)
  | 0, _ => rfl
  | k+1, lab => by
    show sweeps es (k+1) (sweep es lab)=sweep es (sweeps es (k+1) lab)
    rw [sweeps_succ' es k (sweep es lab)]
    rfl

/-! ### Bounded-step reachability -/

/-- `w` is reachable from `v` in at most `k` steps of `A`. -/
def RK (A : Nat → Nat → Prop) (v : Nat) : Nat → Nat → Prop
  | 0, w => w=v
  | k+1, w => RK A v k w ∨ ∃ u, RK A v k u ∧ A u w

theorem rk_mono (A : Nat → Nat → Prop) (v : Nat) {k : Nat} {w : Nat} (h : RK A v k w) : RK A v (k+1) w :=
  Or.inl h

theorem rk_mono_le (A : Nat → Nat → Prop) (v : Nat) {j k : Nat} (hjk : j≤k) {w : Nat} (h : RK A v j w) :
    RK A v k w := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact rk_mono A v ih

theorem rk_of_reach (A : Nat → Nat → Prop) {v w : Nat} (h : Reach A v w) : ∃ k, RK A v k w := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ he ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k+1, Or.inr ⟨_, hk, he⟩⟩

/-- Layers that stop growing stay constant. -/
theorem rk_stall (A : Nat → Nat → Prop) (v j : Nat) (h : ∀ w, RK A v (j+1) w → RK A v j w) :
    ∀ w, RK A v (j+2) w → RK A v (j+1) w := by
  intro w hw
  rcases hw with hw|⟨u, hu, hA⟩
  · exact hw
  · exact Or.inr ⟨u, h u hu, hA⟩

theorem rk_range (A : Nat → Nat → Prop) (n v : Nat) (hv : v<n) (hA : ∀ u w, A u w → w<n) :
    ∀ k w, RK A v k w → w<n
  | 0, w, h => by simp only [RK] at h; omega
  | k+1, w, h => by
    rcases h with h|⟨u, _, hu⟩
    · exact rk_range A n v hv hA k w h
    · exact hA u w hu

open Classical in
/-- Counting the `k`-step layer inside `range n`. -/
noncomputable def layerCount (A : Nat → Nat → Prop) (n v k : Nat) : Nat :=
  (List.range n).countP (fun w => decide (RK A v k w))

theorem countP_le_of_imp {α : Type} (p q : α → Bool) : ∀ (l : List α), (∀ x, x∈l → p x=true → q x=true) →
    l.countP p≤l.countP q
  | [], _ => Nat.le_refl _
  | x::l, h => by
    simp only [List.countP_cons]
    have ih := countP_le_of_imp p q l (fun y hy => h y (by simp [hy]))
    by_cases hp : p x=true
    · rw [iteT hp, iteT (h x (by simp) hp)]; omega
    · rw [iteF hp]; split <;> omega

theorem countP_lt_of_imp {α : Type} (p q : α → Bool) : ∀ (l : List α), (∀ x, x∈l → p x=true → q x=true) →
    (∃ x, x∈l ∧ q x=true ∧ p x=false) → l.countP p<l.countP q
  | [], _, ⟨_, hx, _⟩ => by simp at hx
  | x::l, h, ⟨y, hy, hqy, hpy⟩ => by
    simp only [List.countP_cons]
    have hle := countP_le_of_imp p q l (fun z hz => h z (by simp [hz]))
    rcases List.mem_cons.mp hy with rfl|hy'
    · rw [iteF (by simp [hpy]), iteT hqy]; omega
    · have ih := countP_lt_of_imp p q l (fun z hz => h z (by simp [hz])) ⟨y, hy', hqy, hpy⟩
      by_cases hp : p x=true
      · rw [iteT hp, iteT (h x (by simp) hp)]; omega
      · rw [iteF hp]; split <;> omega

theorem layer_grows (A : Nat → Nat → Prop) (n v : Nat) (hv : v<n) (hA : ∀ u w, A u w → w<n) (j : Nat)
    (hne : ∃ w, RK A v (j+1) w ∧ ¬RK A v j w) : layerCount A n v j<layerCount A n v (j+1) := by
  classical
  unfold layerCount
  obtain ⟨w, h1, h2⟩ := hne
  apply countP_lt_of_imp
  · intro x _ hx; simp only [decide_eq_true_eq] at hx ⊢; exact rk_mono A v hx
  · exact ⟨w, List.mem_range.mpr (rk_range A n v hv hA _ w h1), by simp [h1], by simp [h2]⟩

/-- If layer `k` still differs from layer `k-1`, every earlier layer grew, so the `k`-th
layer has at least `k+1` members inside `range n`. -/
theorem layer_lower (A : Nat → Nat → Prop) (n v : Nat) (hv : v<n) (hA : ∀ u w, A u w → w<n) :
    ∀ k, (∃ w, RK A v (k+1) w ∧ ¬RK A v k w) → k+2≤layerCount A n v (k+1)
  | 0, hne => by
    have h0 : 1≤layerCount A n v 0 := by
      classical
      unfold layerCount
      apply List.countP_pos_iff.mpr
      exact ⟨v, List.mem_range.mpr hv, by simp [RK]⟩
    have := layer_grows A n v hv hA 0 hne
    omega
  | k+1, hne => by
    have hprev : ∃ w, RK A v (k+1) w ∧ ¬RK A v k w := by
      apply Classical.byContradiction
      intro hno
      have hst : ∀ w, RK A v (k+1) w → RK A v k w := by
        intro w hw
        apply Classical.byContradiction
        intro hn
        exact hno ⟨w, hw, hn⟩
      obtain ⟨w, h1, h2⟩ := hne
      exact h2 (rk_stall A v k hst w h1)
    have ih := layer_lower A n v hv hA k hprev
    have := layer_grows A n v hv hA (k+1) hne
    omega

theorem layerCount_le (A : Nat → Nat → Prop) (n v k : Nat) : layerCount A n v k≤n := by
  classical
  unfold layerCount
  exact Nat.le_trans (List.countP_le_length) (by simp)

/-- **Short paths.** Inside `range n`, whatever is reachable is reachable in `n - 1` steps. -/
theorem rk_bound (A : Nat → Nat → Prop) (n v : Nat) (hv : v<n) (hA : ∀ u w, A u w → w<n) :
    ∀ k w, RK A v k w → RK A v (n-1) w := by
  intro k
  induction k with
  | zero => intro w h; exact rk_mono_le A v (Nat.zero_le _) h
  | succ k ih =>
    intro w h
    by_cases hk : k+1≤n-1
    · exact rk_mono_le A v hk h
    · -- layer `k+1` cannot differ from layer `k`
      have hst : RK A v k w := by
        apply Classical.byContradiction
        intro hn
        have := layer_lower A n v hv hA k ⟨w, h, hn⟩
        have := layerCount_le A n v (k+1)
        omega
      exact ih w hst

/-! ### Labels flow along short paths -/

theorem labAt_range (n q : Nat) : labAt (List.range n) q=q := by
  unfold labAt
  by_cases hq : q<n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_range hq]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl

theorem labels_mono (n : Nat) (es : List (Nat × Nat)) (k q : Nat) :
    labAt (sweeps es k (List.range n)) q≤q := by
  induction k with
  | zero => simp [sweeps, labAt_range]
  | succ k ih => rw [sweeps_succ']; exact Nat.le_trans (sweep_mono _ _ q) ih

theorem flow (n : Nat) (es : List (Nat × Nat)) (hes : ∀ p, p∈es → p.1<n ∧ p.2<n) (v : Nat) :
    ∀ k w, RK (Adj es) v k w → labAt (sweeps es k (List.range n)) w≤v
  | 0, w, h => by simp only [RK] at h; subst h; simp [sweeps, labAt_range]
  | k+1, w, h => by
    have hlen : (sweeps es k (List.range n)).length=n := by rw [sweeps_length]; simp
    rw [sweeps_succ']
    rcases h with h|⟨u, hu, hA⟩
    · exact Nat.le_trans (sweep_mono _ _ w) (flow n es hes v k w h)
    · have ih := flow n es hes v k u hu
      rcases hA with hA|hA
      · have := (sweep_pair es (sweeps es k (List.range n)) (u, w) hA
          (by have := hes _ hA; simp only at this ⊢; omega) (by have := hes _ hA; simp only at this ⊢; omega)).2
        exact Nat.le_trans this ih
      · have := (sweep_pair es (sweeps es k (List.range n)) (w, u) hA
          (by have := hes _ hA; simp only at this ⊢; omega) (by have := hes _ hA; simp only at this ⊢; omega)).1
        exact Nat.le_trans this ih

/-! ### Stability -/

theorem labels_le (n : Nat) (es : List (Nat × Nat)) (q : Nat) : labAt (labels n es) q≤q :=
  labels_mono n es n q

theorem labels_lt (n : Nat) (es : List (Nat × Nat)) (q : Nat) (hq : q<n) : labAt (labels n es) q<n :=
  Nat.lt_of_le_of_lt (labels_le n es q) hq

/-- **The 1797-sweep relaxation always stabilises** (generic form): for every list of pairs
with both endpoints below `n`, the labelling after `n` sweeps is stable on every pair. -/
theorem labels_stable (n : Nat) (es : List (Nat × Nat)) (hes : ∀ p, p∈es → p.1<n ∧ p.2<n) :
    stableB es (labels n es)=true := by
  unfold stableB
  apply List.all_eq_true.mpr
  intro p hp
  have ⟨h1, h2⟩ := hes p hp
  have hA : ∀ u w, Adj es u w → w<n := by
    intro u w h
    rcases h with h|h
    · exact (hes _ h).2
    · exact (hes _ h).1
  have hinv := labels_inv n es
  -- each end flows into the other end's final label
  have key : ∀ a b, Adj es a b → a<n → labAt (labels n es) b≤labAt (labels n es) a := by
    intro a b hab ha
    have hr : Reach (Adj es) (labAt (labels n es) a) b :=
      reach_trans (reach_symm (adj_symm es) (hinv a)) (reach_single hab)
    obtain ⟨k, hk⟩ := rk_of_reach _ hr
    have hb := rk_bound _ n _ (labels_lt n es a ha) hA k b hk
    have hf := flow n es hes _ (n-1) b hb
    have hm : labAt (labels n es) b≤labAt (sweeps es (n-1) (List.range n)) b := by
      unfold labels
      have : n=(n-1)+1 := by omega
      rw [this, sweeps_succ', ← this]
      exact sweep_mono _ _ b
    exact Nat.le_trans hm hf
  have e1 := key p.1 p.2 (Or.inl hp) h1
  have e2 := key p.2 p.1 (Or.inr hp) h2
  simp only [beq_iff_eq]
  omega


theorem labels_stable_1797 (es : List (Nat × Nat)) (hes : ∀ p, p∈es → p.1<1797 ∧ p.2<1797) :
    stableB es (labels 1797 es)=true := labels_stable 1797 es hes

end ConvexUnfolding.SectionI.ExteriorTest.LabelStable
