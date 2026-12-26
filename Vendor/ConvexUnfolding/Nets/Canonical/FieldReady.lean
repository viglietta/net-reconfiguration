module

public import ConvexUnfolding.Nets.Canonical.FieldWitness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Linear-size parent witnesses imply recurrence readiness

Each nonroot step names an earlier step producing its parent face. The proof
then establishes the inherited sequential readiness condition symbolically,
without evaluating the growing processed-face list in a closed kernel check.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.PropW.Rows

noncomputable section

def parentIndexOK (a : Nat → Step) (pos : Nat → Nat) (i : Nat) : Bool :=
  decide (sFa (a i) < 3) && decide (sFb (a i) < 3) &&
    (decide (sG (a i) = sF (a i)) ||
      (decide (pos (sF (a i)) < i) && decide (sG (a (pos (sF (a i)))) = sF (a i))))

theorem parentIndexOK_sound (a : Nat → Step) (pos : Nat → Nat) (i : Nat)
    (h : parentIndexOK a pos i = true) :
    (sG (a i) = sF (a i) ∨ ∃ j, j < i ∧ sG (a j) = sF (a i)) ∧
      sFa (a i) < 3 ∧ sFb (a i) < 3 := by
  simp only [parentIndexOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hfa,hfb⟩,hroot | hpar⟩ := h
  · exact ⟨Or.inl hroot,hfa,hfb⟩
  · exact ⟨Or.inr ⟨_,hpar⟩,hfa,hfb⟩

theorem readyRun_range (a : Nat → Step) (start n : Nat) (done : List Nat)
    (hc : ∀ i, start ≤ i → i < start+n →
      (sG (a i) = sF (a i) ∨ ∃ j, j < i ∧ sG (a j) = sF (a i)) ∧
        sFa (a i) < 3 ∧ sFb (a i) < 3)
    (hd : ∀ j, j < start → sG (a j) ∈ done) :
    readyRun done ((List.range' start n).map a) = true := by
  induction n generalizing start done with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hpar,hfa,hfb⟩ := hc start (by omega) (by omega)
    have hs : readyStep done (a start) = true := by
      simp only [readyStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.contains_iff_mem]
      refine ⟨⟨?_,hfa⟩,hfb⟩
      rcases hpar with hroot | ⟨j,hj,he⟩
      · exact Or.inl hroot
      · exact Or.inr (he ▸ hd j hj)
    have ht : readyRun (sG (a start) :: done) ((List.range' (start+1) n).map a) = true := by
      apply ih (start+1) (sG (a start) :: done)
      · intro i hi hn
        exact hc i (by omega) (by omega)
      · intro j hj
        by_cases he : j = start
        · subst j
          exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hd j (by omega))
    change readyStep done (a start) &&
      readyRun (sG (a start) :: done) ((List.range' (start+1) n).map a) = true
    rw [hs,ht]
    rfl

theorem readyRun_of_index_checks (a : Nat → Step) (pos : Nat → Nat) (n : Nat)
    (hc : ∀ i, i < n → parentIndexOK a pos i = true) :
    readyRun [] ((List.range' 0 n).map a) = true := by
  apply readyRun_range a 0 n []
  · intro i hi hn
    exact parentIndexOK_sound a pos i (hc i (by omega))
  · intro j hj
    omega

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.readyRun_of_index_checks
