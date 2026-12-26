import Bridge.LeafPivot

namespace Bridge.Leaf
open SingleCut SingleCut.Column SingleCut.Spokes SingleCut.Column.Seat Plan
variable {ι J S : Type} {h : Hardware ι J} {step : S → S → Prop}
    {place : Seats ι → Switches J → S}

theorem unset (r : Realizes h step place) {a : Seats ι} {j : Switches J}
    {l : ι × Bool} (top : base h a + extra h j = h.U) (start : a l = p) :
    Path step (place a j) (place (Alter a l q) j) 3 ∧
    ∀ k, Fits h (Alter a l q) k := by
  have old : Fits h a j := by unfold Fits; omega
  have e1 := base_alter h a l vacantQ
  have e2 := base_alter h a l vacantP
  have e3 := base_alter h a l q
  simp only [start, SingleCut.Column.cost] at e1 e2 e3
  have f1 : Fits h (Alter a l vacantQ) j := by unfold Fits; omega
  have f2 : Fits h (Alter a l vacantP) j := by unfold Fits; omega
  have f3 : ∀ k, Fits h (Alter a l q) k := by
    intro k
    have m := h.large l
    have n := h.small l
    have hi := extra_le h j
    have hk := extra_le h k
    unfold Fits
    omega
  refine ⟨?_, f3⟩
  have e := r.turn (l := l) old f1 (by rw [start, alter_at]; exact .drop)
    (fun k hk => (alter_other a _ hk).symm)
  have d := r.turn (l := l) f1 f2 (by simp only [alter_at]; exact .transfer)
    (by intro k hk; rw [alter_other _ _ hk, alter_other _ _ hk])
  have c := r.turn (l := l) f2 (f3 j) (by simp only [alter_at]; exact .insert)
    (by intro k hk; rw [alter_other _ _ hk, alter_other _ _ hk])
  exact .step e (.step d (.single c))

theorem sweep (r : Realizes h step place) (nd : h.items.Nodup) {a : Seats ι}
    (allFit : ∀ k, Fits h a k) (u v : Switches J) :
    Path step (place a u) (place a v) (hamming h.items u v) := by
  suffices aux : ∀ xs : List J, xs.Nodup → ∀ w : Switches J, (∀ i, i ∉ xs → w i = v i) →
      Path step (place a w) (place a v) (hamming xs w v) from
    aux h.items nd u (fun i n => (n (h.allItems i)).elim)
  intro xs
  induction xs with
  | nil =>
    intro _ w agree
    have e : w = v := funext fun i => agree i (by simp)
    rw [e]
    exact .refl _
  | cons i xs ih =>
    intro uniq w agree
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp uniq
    by_cases eq : w i = v i
    · rw [show hamming (i :: xs) w v = hamming xs w v by simp [hamming,eq]]
      apply ih uniq
      intro k nk
      by_cases e : k = i
      · exact e.symm ▸ eq
      · exact agree k (by simp [e,nk])
    · let w' := Alter w i (v i)
      have s := r.toggle (l := i) (allFit w) (allFit w')
        (by simpa [w'] using eq) (fun k hk => (alter_other w _ hk).symm)
      have same : hamming xs w v = hamming xs w' v := by
        unfold hamming
        apply List.countP_congr
        intro k mem
        have ne : k ≠ i := by intro e; subst k; contradiction
        rw [show w' k = w k from alter_other _ _ ne]
      rw [show hamming (i :: xs) w v = 1 + hamming xs w' v by
        rw [← same]
        simp [hamming,eq,Nat.add_comm]]
      apply Walk.step (w := unitCost) s
      apply ih uniq
      intro k nk
      by_cases e : k = i
      · subst k; exact alter_at w i (v i)
      · rw [show w' k = w k from alter_other _ _ e]
        exact agree k (by simp [e,nk])

theorem flip (r : Realizes h step place) (nd : h.items.Nodup)
    (sym : ∀ {s t}, step s t → step t s) {legal : (ι → Bool) → Prop}
    {x y : ι → Bool} {u v : Switches J}
    (hx : base h (choose x) + extra h u = h.U)
    (hy : base h (choose y) + extra h v = h.U) (f : Flip legal x y) :
    Path step (place (choose x) u) (place (choose y) v) (6 + hamming h.items u v) := by
  obtain ⟨_, _, i, _, same⟩ := f
  obtain ⟨left, safe⟩ := unset r (l := (i, x i)) hx (by simp [choose])
  obtain ⟨right, _⟩ := unset r (l := (i, y i)) hy (by simp [choose])
  have mid : Alter (choose x) (i,x i) q = Alter (choose y) (i,y i) q := by
    funext ⟨j,b⟩
    by_cases eq : j = i
    · subst j
      simp only [Alter, Prod.mk.injEq, true_and, choose]
      cases b <;> cases ex : x i <;> cases ey : y i <;> simp
    · simp [Alter,choose,eq,same j eq]
  rw [← mid] at right
  rw [show 6 + hamming h.items u v = 3 + (hamming h.items u v + 3) by omega]
  exact left.trans ((sweep r nd safe u v).trans (right.reverse sym (fun _ _ => rfl)))

variable {s m : Nat} {inc : Nat → Fin m → Prop} {valid : Masks.Mask m → Bool}

theorem lift (d : Problem ι) {t : Table ι (Slots.Item d.cnf) s m}
    {num : Vertex ι (Slots.Item d.cnf) s → Nat} (numbering : Numbered t num inc)
    (g2 : ∀ a j, Fits d.hardware a j → valid (Spokes.place t.layout a j) = true)
    {x y : ι → Bool} {n : Nat} (path : Flips d x y n) :
    Path (Step valid inc) (Spokes.place t.layout (choose x) (d.switches x))
      (Spokes.place t.layout (choose y) (d.switches y)) n := by
  induction path with
  | refl => exact .refl _
  | step e _ ih =>
    have f := flip (numbering.realizes _ g2) (Slots.nodup _) (fun e => e.symmetric)
      (d.paid e.1) (d.paid e.2.1) e
    exact f.trans ih

end Bridge.Leaf
