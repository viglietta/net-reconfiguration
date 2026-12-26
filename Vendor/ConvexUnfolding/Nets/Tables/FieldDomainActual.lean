module

public import ConvexUnfolding.Nets.Tables.FieldDomainRun

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact presence projection of EXT's actual propagation

Mapping Option.isSome over the unchanged rational propagation produces exactly
the proved Boolean traversal. The rational payload is never evaluated. This
gives actual propagate completeness for every bounded selected-hinge graph.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.ConnectedDevelopment (Reach)

def presence {α : Type} (s : List (Option α) × List Nat) : DomainState :=
  (s.1.map Option.isSome,s.2)

theorem presence_getD {α : Type} (bs : List (Option α)) (q : Nat) :
    (bs.map Option.isSome).getD q false=(bs.getD q none).isSome := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases bs[q]? <;> rfl

def valueMark {α β : Type} (target : β → Nat) (value : β → α)
    (s : List (Option α) × List Nat) (b : β) : List (Option α) × List Nat :=
  if (s.1.getD (target b) none).isSome then s
  else (s.1.set (target b) (some (value b)),target b::s.2)

theorem presence_mark {α β : Type} (target : β → Nat) (value : β → α)
    (s : List (Option α) × List Nat) (b : β) :
    presence (valueMark target value s b)=domainMark (presence s) (target b) := by
  unfold valueMark domainMark
  change presence (if (s.1.getD (target b) none).isSome then s else
      (s.1.set (target b) (some (value b)),target b::s.2))=
    if (s.1.map Option.isSome).getD (target b) false then presence s else
      ((s.1.map Option.isSome).set (target b) true,target b::s.2)
  rw [presence_getD]
  split
  · rfl
  · simp only [presence,List.map_set,Option.isSome_some]

theorem presence_fold {α β : Type} (target : β → Nat) (value : β → α) :
    ∀ (xs : List β) (s : List (Option α) × List Nat),
      presence (xs.foldl (valueMark target value) s)=domainPush (xs.map target) (presence s) := by
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
    intro s
    change presence (xs.foldl (valueMark target value) (valueMark target value s x))=
      domainPush (xs.map target) (domainMark (presence s) (target x))
    rw [ih,presence_mark]

def domainAdj (sel : List (Nat × Nat × (Nat × Nat))) (f : Nat) : List Nat :=
  (adjOf sel f).map Prod.fst

theorem presence_propStep (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (s : List (Option (Rat × Q2)) × List Nat) :
    presence (propStep P H N L sel s)=domainStep (domainAdj sel) (presence s) := by
  rcases s with ⟨bs,stack⟩
  cases stack with
  | nil => rfl
  | cons f rest =>
    let fld := (bs.getD f none).getD (0,(0,0))
    let uf := fieldAt P H N L f fld
    let value := fun gab : Nat × Nat × Nat =>
      let pa := lP P N L gab.2.1
      let pb := lP P N L gab.2.2
      let ed := sub2 pb pa
      let want := sub2 (sub2 (uf pb) (uf pa)) (capS P H N L gab.1 ed)
      let om2 := dot2 want (J2 ed)/dot2 ed ed
      let tr2 := sub2 (sub2 (uf pa) (capS P H N L gab.1 pa)) (scale2 om2 (J2 pa))
      (om2,tr2)
    change presence ((adjOf sel f).foldl (valueMark Prod.fst value) (bs,rest))=
      domainPush ((adjOf sel f).map Prod.fst) (presence (bs,rest))
    exact presence_fold Prod.fst value (adjOf sel f) (bs,rest)

theorem presence_propIter (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) : ∀ (k : Nat) (s : List (Option (Rat × Q2)) × List Nat),
      presence (iterN (propStep P H N L sel) k s)=
        iterN (domainStep (domainAdj sel)) k (presence s) := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro s
    rw [iterN,iterN,ih,presence_propStep]

theorem propagate_domain (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat) :
    (propagate P H N L sel root).map Option.isSome=
      (iterN (domainStep (domainAdj sel)) 1798 (domainInit 1797 root)).1 := by
  have h := congrArg Prod.fst (presence_propIter P H N L sel 1798
    (((List.replicate 1797 none).set root (some (0,(0,0)))),[root]))
  simpa only [presence,propagate,domainInit,List.map_set,List.map_replicate,
    Option.isSome_none,Option.isSome_some] using h

/-- Actual rational propagation is defined on every vertex reachable from its
root. This theorem is uniform in all geometric and height payloads. -/
theorem propagate_complete (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat)
    (hbound : ∀ f g, g∈domainAdj sel f → g<1797) (hr : root<1797) (q : Nat)
    (hq : Reach (fun f g => g∈domainAdj sel f) root q) :
    ((propagate P H N L sel root).getD q none).isSome=true := by
  have h := domain_complete (domainAdj sel) 1797 root 1798 hbound hr (by decide) q hq
  change (iterN (domainStep (domainAdj sel)) 1798 (domainInit 1797 root)).1.getD q false=true at h
  rw [← propagate_domain P H N L sel root,presence_getD] at h
  exact h

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.propagate_complete
