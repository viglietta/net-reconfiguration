module

public import ConvexUnfolding.Nets.Canonical.WExplicitPairs
public import ConvexUnfolding.Nets.Canonical.WPairCoverageB
public import ConvexUnfolding.Nets.Canonical.WNearTransfer

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Recovering the admissible axes from the fixed W sweep

The witnesses retain the integer horizontal, vertical, or moving-edge axis
that certified the strictly separated pair. The same checked sweep bands
also specify the exact index for the residual touching pairs.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.SectionI.PropW.IdentCheck ConvexUnfolding.SectionI.PropW.IdentCore
open ConvexUnfolding.SectionI.PropW.Rows

noncomputable section

private theorem w_rank_interval (f : Nat → Int) (n : Nat)
    (h : ∀ i, i+1<n → f i≤f (i+1)) (i j : Nat) (hij : i≤j) (hj : j<n) : f i≤f j := by
  induction j with
  | zero => have e : i=0 := by omega
            rw [e]
            exact Int.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]; exact Int.le_refl _
    · exact Int.le_trans (ih (by omega) (by omega)) (h j hj)

theorem w_sweep_axes (fc : Nat → Tri3) (S : WSweep) (ce : Nat → CoreE) (n m : Nat)
    (hs : ∀ i, i<n → wOrdered fc S n i=true) (hr : ∀ i, i<n → wNearRow fc S ce m i=true)
    (a b : Nat) (ha : a<n) (hb : b<n) (hn : a≠b) : WExplicitPair fc ce m a b ∨ WExplicitPair fc ce m b a := by
  have ho (i : Nat) (hi : i<n) := hs i hi
  simp only [wOrdered,Bool.and_eq_true,decide_eq_true_eq] at ho
  have mono (i : Nat) (hi : i+1<n) : S.low i≤S.low (i+1) :=
    (ho i (by omega)).1.1.2.resolve_left (by omega)
  have bound (i : Nat) (hi : i<n) (k : Nat) (hk : k<3) :=
    of_decide_eq_true (List.all_eq_true.mp (ho i hi).2 k (List.mem_range.mpr hk))
  have pair (i j : Nat) (hi : i<n) (hj : j<n) (hij : i<j) : WExplicitPair fc ce m (S.face i) (S.face j) := by
    by_cases hc : j<S.cut i
    · have hmem : j∈List.range' (i+1) (S.cut i-(i+1)) := List.mem_range'_1.mpr ⟨by omega,by omega⟩
      have h := List.all_eq_true.mp (hr i hi) j hmem
      dsimp only at h
      split at h
      · have hy := of_decide_eq_true h
        refine Or.inr (Or.inl ?_)
        intro k hk l hl
        have h0 := (bound i hi k hk).2.2.2
        have h1 := (bound j hj l hl).2.2.1
        simp only [isd,Int.zero_mul,Int.one_mul]
        omega
      · split at h
        · have hy := of_decide_eq_true h
          refine Or.inr (Or.inr (Or.inl ?_))
          intro k hk l hl
          have h0 := (bound i hi k hk).2.2.1
          have h1 := (bound j hj l hl).2.2.2
          simp only [isd,Int.zero_mul,Int.neg_one_mul]
          omega
        · rename_i h1
          let q := S.next i (j-i-1)
          by_cases hq : q<14
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨q-2,by omega,?_⟩)))
            have hq0 : q≠0 := by assumption
            have hq1 : q≠1 := h1
            rw [show q-2+2=q by omega]
            change wNear fc ce m (S.face i) (S.face j) q=true at h
            rw [wNear,ite_eq_left hq] at h
            intro k hk l hl
            exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk)) l (List.mem_range.mpr hl))
          · change wNear fc ce m (S.face i) (S.face j) q=true at h
            rw [wNear,ite_eq_right hq] at h
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q-14,of_decide_eq_true h⟩)))
    · have hf : S.high i<S.low (S.cut i) := (ho i hi).1.2.resolve_left (by omega)
      have hm := w_rank_interval S.low n mono (S.cut i) j (by omega) hj
      apply Or.inl
      intro k hk l hl
      have h0 := (bound i hi k hk).2.1
      have h1 := (bound j hj l hl).1
      simp only [isd,Int.zero_mul,Int.neg_one_mul]
      omega
  obtain ⟨hai,hae,_,_,_⟩ := (ho a ha).1.1.1
  obtain ⟨hbi,hbe,_,_,_⟩ := (ho b hb).1.1.1
  have hne : S.rank a≠S.rank b := fun e => hn (hae.symm.trans ((congrArg S.face e).trans hbe))
  by_cases h : S.rank a<S.rank b
  · exact Or.inl (by simpa only [hae,hbe] using pair _ _ hai hbi h)
  · exact Or.inr (by simpa only [hae,hbe] using pair _ _ hbi hai (by omega))

theorem w_explicit_b (a b : Nat) (ha : a<49) (hb : b<49) (hne : a≠b) :
    WExplicitPair fcB coreB 363 a b ∨ WExplicitPair fcB coreB 363 b a :=
  w_sweep_axes fcB wSweepB coreB 49 363 (fun i hi => (wSweepB_certificate i hi).1)
    (fun i hi => (wSweepB_certificate i hi).2) a b ha hb hne

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_explicit_b
