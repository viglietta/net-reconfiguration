module

public import ConvexUnfolding.Nets.Tables.FieldDomainCore

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Bounded completeness of the presence-bit stack traversal

A traversal with n presence bits finishes all pending pops in at most n steps.
Every vertex reachable from its valid root is then present. The graph need not
be a tree; the presence test prevents repeated discoveries.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext (iterN)
open ConvexUnfolding.ConnectedDevelopment (Reach)

theorem domain_iter_facts (adj : Nat → List Nat) (n : Nat)
    (hbound : ∀ f g, g∈adj f → g<n) : ∀ (k : Nat) (s : DomainState), s.1.length=n →
    (iterN (domainStep adj) k s).1.length=n ∧
    (∀ q, DomainSeen s q → DomainSeen (iterN (domainStep adj) k s) q) ∧
    (DomainClosedExcept adj s → DomainClosedExcept adj (iterN (domainStep adj) k s)) := by
  intro k
  induction k with
  | zero => intro s hlen; exact ⟨hlen,fun _ h => h,fun h => h⟩
  | succ k ih =>
    intro s hlen
    have hs := domainStep_facts adj n hbound s hlen
    have ht := ih (domainStep adj s) hs.1
    exact ⟨ht.1,fun q h => ht.2.1 q (hs.2.1 q h),fun h => ht.2.2 (hs.2.2.1 h)⟩

theorem domain_iter_empty (adj : Nat → List Nat) : ∀ (k : Nat) (s : DomainState),
    s.2=[] → iterN (domainStep adj) k s=s := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro s hs
    have he : domainStep adj s=s := by unfold domainStep; rw [hs]
    rw [iterN,he]
    exact ih s hs

theorem domain_iter_exhausts (adj : Nat → List Nat) (n : Nat)
    (hbound : ∀ f g, g∈adj f → g<n) : ∀ (k : Nat) (s : DomainState),
    s.1.length=n → domainPotential s≤k → (iterN (domainStep adj) k s).2=[] := by
  intro k
  induction k with
  | zero =>
    intro s _ hs
    change s.2=[]
    apply List.length_eq_zero_iff.mp
    unfold domainPotential at hs
    omega
  | succ k ih =>
    intro s hlen hs
    by_cases he : s.2=[]
    · rw [domain_iter_empty adj (k+1) s he]
      exact he
    · have hstep := domainStep_facts adj n hbound s hlen
      have hdec := hstep.2.2.2 he
      exact ih (domainStep adj s) hstep.1 (by omega)

def domainInit (n root : Nat) : DomainState :=
  ((List.replicate n false).set root true,[root])

theorem domainInit_seen (n root q : Nat) (hr : root<n) :
    DomainSeen (domainInit n root) q ↔ q=root := by
  change ((List.replicate n false).set root true).getD q false=true ↔ q=root
  rw [bool_getD_set_true _ _ _ (by simpa using hr)]
  have hf : (List.replicate n false).getD q false=false := by
    by_cases h : q<n <;> simp [List.getElem?_replicate,h]
  rw [hf]
  by_cases h : q=root <;> simp [h]

theorem domainInit_potential (n root : Nat) (hr : root<n) :
    domainPotential (domainInit n root)=n := by
  have h := bool_set_count (List.replicate n false) root (by simpa using hr) (by simp [hr])
  simpa only [domainPotential,domainInit,List.length_singleton,List.count_replicate_self] using h

/-- Completeness of the unchanged iterN stack schedule after at least n pops. -/
theorem domain_complete (adj : Nat → List Nat) (n root k : Nat)
    (hbound : ∀ f g, g∈adj f → g<n) (hr : root<n) (hk : n≤k) (q : Nat)
    (hq : Reach (fun f g => g∈adj f) root q) :
    DomainSeen (iterN (domainStep adj) k (domainInit n root)) q := by
  have hlen : (domainInit n root).1.length=n := by simp [domainInit]
  have hinit : DomainClosedExcept adj (domainInit n root) := by
    intro f hf hn
    have he : f=root := (domainInit_seen n root f hr).mp hf
    subst he
    exact False.elim (hn (by simp [domainInit]))
  have hrun := domain_iter_facts adj n hbound k (domainInit n root) hlen
  have hempty := domain_iter_exhausts adj n hbound k (domainInit n root) hlen
    (by rw [domainInit_potential n root hr]; exact hk)
  have hclosed := hrun.2.2 hinit
  have hroot := hrun.2.1 root ((domainInit_seen n root root hr).mpr rfl)
  induction hq with
  | refl => exact hroot
  | step hp hedge ih =>
    exact hclosed _ ih (by rw [hempty]; simp) _ hedge

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.domain_complete
