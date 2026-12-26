module

public import ConvexUnfolding.Nets.Canonical.FieldWitness

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Coincidence certificates for W-tree corners

Each child inherits the representatives of its two hinge corners. Its third
corner represents itself. Per-face representatives therefore preserve corner
values in every development or field that glues the listed endpoints.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.PropW.Rows

noncomputable section

def wClassStep (rep : Nat → Nat → Nat) (s : Step) : Bool :=
  (List.range 3).all fun k => decide ((sG s≠sF s ∧ k=sKa s → sFa s<3 ∧ rep (sG s) k=rep (sF s) (sFa s)) ∧
    (sG s≠sF s ∧ k=sKb s → sFb s<3 ∧ rep (sG s) k=rep (sF s) (sFb s)) ∧
    ((sG s=sF s ∨ (k≠sKa s ∧ k≠sKb s)) → rep (sG s) k=3*sG s+k))

private theorem w_self_location {α : Type} (Q : Nat → Nat → α) (rep : Nat → Nat → Nat) (g k : Nat)
    (hk : k<3) (h : rep g k=3*g+k) : Q g k=Q (rep g k/3) (rep g k%3) := by
  rw [h,show (3*g+k)/3=g by omega,show (3*g+k)%3=k by omega]

private theorem w_classes_aux {α : Type} (Q : Nat → Nat → α) (rep : Nat → Nat → Nat)
    (done : List Nat) (ss : List Step) (hr : readyRun done ss=true)
    (hd : ∀ g∈done, ∀ k, k<3 → Q g k=Q (rep g k/3) (rep g k%3))
    (hs : ∀ s∈ss, wClassStep rep s=true ∧ (sG s≠sF s →
      Q (sG s) (sKa s)=Q (sF s) (sFa s) ∧ Q (sG s) (sKb s)=Q (sF s) (sFb s))) :
    ∀ g∈ss.map sG, ∀ k, k<3 → Q g k=Q (rep g k/3) (rep g k%3) := by
  induction ss generalizing done with
  | nil => simp
  | cons s ss ih =>
    have hp := Bool.and_eq_true_iff.mp hr
    have h := hp.1
    simp only [readyStep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
    obtain ⟨hl,hg⟩ := hs s (List.mem_cons_self ..)
    have localEq (k : Nat) (hk : k<3) : Q (sG s) k=Q (rep (sG s) k/3) (rep (sG s) k%3) := by
      have hc := of_decide_eq_true (List.all_eq_true.mp hl k (List.mem_range.mpr hk))
      by_cases e : sG s=sF s
      · exact w_self_location Q rep _ k hk (hc.2.2 (Or.inl e))
      have hf := h.1.1.resolve_left e
      by_cases ka : k=sKa s
      · have hr := hc.1 ⟨e,ka⟩
        rw [hr.2,ka,(hg e).1,hd _ hf _ hr.1]
      by_cases kb : k=sKb s
      · have hr := hc.2.1 ⟨e,kb⟩
        rw [hr.2,kb,(hg e).2,hd _ hf _ hr.1]
      exact w_self_location Q rep _ k hk (hc.2.2 (Or.inr ⟨ka,kb⟩))
    intro g hm k hk
    rcases List.mem_cons.mp hm with rfl|ht
    · exact localEq k hk
    · exact ih _ hp.2 (fun i hh => (List.mem_cons.mp hh).elim (fun h0 => h0 ▸ localEq) (hd i))
        (fun t hm => hs t (List.mem_cons_of_mem s hm)) g ht k hk

theorem w_classes_glued {α : Type} (Q : Nat → Nat → α) (rep : Nat → Nat → Nat)
    (ss : List Step) (hr : readyRun [] ss=true)
    (hs : ∀ s∈ss, wClassStep rep s=true ∧ (sG s≠sF s →
      Q (sG s) (sKa s)=Q (sF s) (sFa s) ∧ Q (sG s) (sKb s)=Q (sF s) (sFb s)))
    (g k f l : Nat) (hg : g∈ss.map sG) (hf : f∈ss.map sG) (hk : k<3) (hl : l<3)
    (h : rep g k=rep f l) : Q g k=Q f l := by
  have he := w_classes_aux Q rep [] ss hr (by simp) hs
  calc Q g k=Q (rep g k/3) (rep g k%3) := he g hg k hk
       _=Q (rep f l/3) (rep f l%3) := by rw [h]
       _=Q f l := (he f hf l hl).symm

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_classes_glued
