module

public import ConvexUnfolding.Nets.Validation.StrictHull

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Nonrepeating chains of edges in the actual cyclic vertex link
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.CycleWalk

open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI.Val (LinkCycle nxt nxt_lt sort3)

def pred (n i : Nat) : Nat := if i=0 then n-1 else i-1

theorem inv_forward (n i : Nat) (hi : i<n) : pred n (nxt n i)=i := by
  unfold pred nxt; split <;> split <;> omega

theorem inv_backward (n i : Nat) (hi : i<n) : nxt n (pred n i)=i := by
  unfold pred nxt; split <;> split <;> omega

theorem step_dir (n k : Nat) (f : Nat → Nat) (bounded : ∀i, i<k → f i<n)
    (simple : ∀i j, i<j → j<k → f i≠f j)
    (adj : ∀i, i+1<k → f (i+1)=nxt n (f i) ∨ f (i+1)=pred n (f i)) :
    (∀i, i+1<k → f (i+1)=nxt n (f i)) ∨ (∀i, i+1<k → f (i+1)=pred n (f i)) := by
  by_cases h : 1<k
  · rcases adj 0 h with hdir|hdir
    · left
      intro i
      induction i with
      | zero => intro _; exact hdir
      | succ i ih =>
        intro hi
        rcases adj (i+1) hi with e|e
        · exact e
        · have s := ih (by omega)
          rw [s,inv_forward n (f i) (bounded i (by omega))] at e
          exact False.elim (simple i (i+2) (by omega) (by omega) e.symm)
    · right
      intro i
      induction i with
      | zero => intro _; exact hdir
      | succ i ih =>
        intro hi
        rcases adj (i+1) hi with e|e
        · have s := ih (by omega)
          rw [s,inv_backward n (f i) (bounded i (by omega))] at e
          exact False.elim (simple i (i+2) (by omega) (by omega) e.symm)
        · exact e
  · left; intro i hi; omega

def shift (n s i : Nat) : Nat := if s+i<n then s+i else s+i-n
def opp (n i : Nat) : Nat := if i=0 then 0 else n-i

def pos (forward : Bool) (n start i : Nat) := shift n start (if forward then i else opp n i)

theorem pos_zero (forward : Bool) (n s : Nat) (hs : s<n) : pos forward n s 0=s := by
  cases forward <;> simp [pos,shift,opp,hs]

theorem pos_lt (forward : Bool) (n s i : Nat) (hs : s<n) (hi : i<n) : pos forward n s i<n := by
  cases forward <;> simp only [pos,Bool.false_eq_true,↓reduceIte] <;> unfold shift
  all_goals try unfold opp
  all_goals repeat first | split | omega

theorem pos_injective (forward : Bool) (n s i j : Nat) (hs : s<n) (hi : i<n) (hj : j<n)
    (he : pos forward n s i=pos forward n s j) : i=j := by
  cases forward <;> simp only [pos,Bool.false_eq_true,↓reduceIte] at he <;> unfold shift at he
  all_goals try unfold opp at he
  all_goals repeat first | split at he | omega

theorem pos_step (forward : Bool) (n s i : Nat) (hs : s<n) (hi : i<n) :
    pos forward n s (nxt n i) = if forward then nxt n (pos forward n s i) else pred n (pos forward n s i) := by
  cases forward <;> simp only [pos,Bool.false_eq_true,↓reduceIte] <;> unfold shift nxt
  all_goals try unfold opp
  all_goals try unfold pred
  all_goals repeat first | split | omega

def reorder (forward : Bool) (l : List Nat) (s : Nat) : List Nat :=
  List.ofFn (n:=l.length) (fun j => l.getD (pos forward l.length s j.val) 0)

theorem idx (forward : Bool) (l : List Nat) (s i : Nat) (hi : i<l.length) :
    (reorder forward l s).getD i 0=l.getD (pos forward l.length s i) 0 := by
  have h : i<(reorder forward l s).length := by simpa [reorder] using hi
  rw [←List.getElem_eq_getD (h:=h)]
  simp [reorder]

theorem sorted_swap (a b c : Nat) : sort3 a b c=sort3 a c b := by
  unfold sort3
  repeat first | split | rfl | (congr 1 <;> omega) | omega

theorem reorder_link (fs : List FacetLabel) (a : Nat) (l : List Nat) (hc : LinkCycle fs a l)
    (forward : Bool) (s : Nat) (hs : s<l.length) : LinkCycle fs a (reorder forward l s) := by
  have len : (reorder forward l s).length=l.length := by simp [reorder]
  obtain ⟨hk,hd,ha,hf⟩ := hc
  refine ⟨by omega,?_,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    rw [List.getElem_eq_getD (fallback:=0),List.getElem_eq_getD (fallback:=0),idx _ _ _ _ (by omega),idx _ _ _ _ (by omega)]
    apply SectionI.Val.getD_ne_of_ne l hd _ _ (pos_lt _ _ _ _ hs (by omega)) (pos_lt _ _ _ _ hs (by omega))
    intro e
    have := pos_injective _ _ _ _ _ hs (by omega) (by omega) e; omega
  · intro h
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_eq_getD (fallback:=0),idx _ _ _ _ (by omega)] at e
    exact ha (e ▸ SectionI.Val.getD_mem_of_lt l _ (pos_lt _ _ _ _ hs (by omega)))
  · intro i hi
    rw [len] at hi ⊢
    have hni := nxt_lt l.length i (by omega)
    rw [idx _ _ _ _ hi,idx _ _ _ _ hni,pos_step _ _ _ _ hs hi]
    cases forward
    · let j := pos false l.length s i
      have hj := pos_lt false _ _ _ hs hi
      have hj' : pred l.length j<l.length := by unfold pred; split <;> omega
      have e := hf (pred l.length j) hj'
      rw [inv_backward _ _ hj,sorted_swap] at e
      exact e
    · exact hf _ (pos_lt _ _ _ _ hs hi)

end ConvexUnfolding.SectionJ.CycleWalk

#print axioms ConvexUnfolding.SectionJ.CycleWalk.reorder_link
