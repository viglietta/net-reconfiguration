module

public import ConvexUnfolding.Nets.Canonical.X1PropC

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Boolean domain of the actual stack propagation: local invariants

Only presence bits and the pending stack are considered here. The next module
proves bounded completeness; an exact projection theorem will connect these
ordinary data functions to EXT's unchanged Option-valued propagation.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

abbrev DomainState := List Bool × List Nat

def DomainSeen (s : DomainState) (q : Nat) : Prop := s.1.getD q false=true

def domainPotential (s : DomainState) : Nat := s.1.count false+s.2.length

def domainMark (s : DomainState) (q : Nat) : DomainState :=
  if s.1.getD q false then s else (s.1.set q true,q::s.2)

def domainPush (qs : List Nat) (s : DomainState) : DomainState := qs.foldl domainMark s

def domainStep (adj : Nat → List Nat) (s : DomainState) : DomainState :=
  match s.2 with
  | [] => s
  | f::rest => domainPush (adj f) (s.1,rest)

theorem bool_getD_set_true (bs : List Bool) (g q : Nat) (hg : g<bs.length) :
    (bs.set g true).getD q false=if q=g then true else bs.getD q false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_set]
  by_cases h : q=g
  · subst h
    simp [hg]
  · simp [h,Ne.symm h]

theorem bool_set_count (bs : List Bool) (g : Nat) (hg : g<bs.length)
    (hf : bs.getD g false=false) : (bs.set g true).count false+1=bs.count false := by
  induction bs generalizing g with
  | nil => simp at hg
  | cons b bs ih =>
    cases g with
    | zero =>
      have hb : b=false := by simpa using hf
      simp [hb]
    | succ g =>
      have hi : g<bs.length := by simp only [List.length_cons] at hg; omega
      have hf' : bs.getD g false=false := by simpa using hf
      have h := ih g hi hf'
      cases b <;> simp [List.set_cons_succ] <;> omega

theorem domainMark_facts (s : DomainState) (g : Nat) (hg : g<s.1.length) :
    (domainMark s g).1.length=s.1.length ∧
    domainPotential (domainMark s g)=domainPotential s ∧
    (∀ q, DomainSeen s q → DomainSeen (domainMark s g) q) ∧
    (∀ q, q∈s.2 → q∈(domainMark s g).2) ∧
    (∀ q, DomainSeen (domainMark s g) q → DomainSeen s q ∨ q∈(domainMark s g).2) ∧
    DomainSeen (domainMark s g) g := by
  cases h : s.1.getD g false with
  | true =>
    have he : domainMark s g=s := by unfold domainMark; rw [h]; rfl
    rw [he]
    exact ⟨rfl,rfl,fun _ h => h,fun _ h => h,fun _ h => Or.inl h,h⟩
  | false =>
    have he : domainMark s g=(s.1.set g true,g::s.2) := by unfold domainMark; rw [h]; rfl
    rw [he]
    refine ⟨List.length_set,?_,?_,?_,?_,?_⟩
    · have hc := bool_set_count s.1 g hg h
      simp only [domainPotential,List.length_cons]
      omega
    · intro q hq
      change (s.1.set g true).getD q false=true
      rw [bool_getD_set_true _ _ _ hg]
      split
      · rfl
      · exact hq
    · exact fun q hq => List.mem_cons_of_mem _ hq
    · intro q hq
      change (s.1.set g true).getD q false=true at hq
      rw [bool_getD_set_true _ _ _ hg] at hq
      split at hq
      next he => exact Or.inr (List.mem_cons.mpr (Or.inl he))
      next => exact Or.inl hq
    · change (s.1.set g true).getD g false=true
      rw [bool_getD_set_true _ _ _ hg]
      simp

theorem domainPush_facts : ∀ (qs : List Nat) (s : DomainState),
    (∀ q, q∈qs → q<s.1.length) →
    (domainPush qs s).1.length=s.1.length ∧
    domainPotential (domainPush qs s)=domainPotential s ∧
    (∀ q, DomainSeen s q → DomainSeen (domainPush qs s) q) ∧
    (∀ q, q∈s.2 → q∈(domainPush qs s).2) ∧
    (∀ q, DomainSeen (domainPush qs s) q → DomainSeen s q ∨ q∈(domainPush qs s).2) ∧
    (∀ q, q∈qs → DomainSeen (domainPush qs s) q) := by
  intro qs
  induction qs with
  | nil =>
    intro s _
    exact ⟨rfl,rfl,fun _ h => h,fun _ h => h,fun _ h => Or.inl h,by simp⟩
  | cons g gs ih =>
    intro s hs
    have hm := domainMark_facts s g (hs g (by simp))
    have ht := ih (domainMark s g) (fun q hq => by
      rw [hm.1]
      exact hs q (List.mem_cons_of_mem _ hq))
    change (domainPush gs (domainMark s g)).1.length=s.1.length ∧ _
    refine ⟨ht.1.trans hm.1,ht.2.1.trans hm.2.1,?_,?_,?_,?_⟩
    · exact fun q hq => ht.2.2.1 q (hm.2.2.1 q hq)
    · exact fun q hq => ht.2.2.2.1 q (hm.2.2.2.1 q hq)
    · intro q hq
      rcases ht.2.2.2.2.1 q hq with hq|hq
      · rcases hm.2.2.2.2.1 q hq with hq|hq
        · exact Or.inl hq
        · exact Or.inr (ht.2.2.2.1 q hq)
      · exact Or.inr hq
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ht.2.2.1 _ hm.2.2.2.2.2
      · exact ht.2.2.2.2.2 q hq

def DomainClosedExcept (adj : Nat → List Nat) (s : DomainState) : Prop :=
  ∀ f, DomainSeen s f → f∉s.2 → ∀ g, g∈adj f → DomainSeen s g

theorem domainStep_facts (adj : Nat → List Nat) (n : Nat)
    (hbound : ∀ f g, g∈adj f → g<n) (s : DomainState) (hlen : s.1.length=n) :
    (domainStep adj s).1.length=n ∧
    (∀ q, DomainSeen s q → DomainSeen (domainStep adj s) q) ∧
    (DomainClosedExcept adj s → DomainClosedExcept adj (domainStep adj s)) ∧
    (s.2≠[] → domainPotential (domainStep adj s)+1=domainPotential s) := by
  rcases s with ⟨bs,stack⟩
  cases stack with
  | nil =>
    simp only [domainStep]
    exact ⟨hlen,fun _ h => h,fun h => h,by simp⟩
  | cons f rest =>
    have hp := domainPush_facts (adj f) (bs,rest) (fun g hg => by rw [hlen]; exact hbound f g hg)
    simp only [domainStep]
    refine ⟨hp.1.trans hlen,hp.2.2.1,?_,?_⟩
    · intro hclosed q hq hnot g hg
      rcases hp.2.2.2.2.1 q hq with hold|hqueued
      · by_cases he : q=f
        · subst he
          exact hp.2.2.2.2.2 g hg
        · have hnrest : q∉rest := fun h => hnot (hp.2.2.2.1 q h)
          have hprev := hclosed q hold (by simp [he,hnrest]) g hg
          exact hp.2.2.1 g hprev
      · exact False.elim (hnot hqueued)
    · intro _
      have he := hp.2.1
      simp only [domainPotential,List.length_cons] at he ⊢
      omega

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.domainStep_facts
