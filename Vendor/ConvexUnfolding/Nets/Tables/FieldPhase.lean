module

public import ConvexUnfolding.Nets.Heights.Retained
public import ConvexUnfolding.Nets.Canonical.X1Relabel
public import ConvexUnfolding.Nets.Exterior.X1Rescale

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Common phase selection on an actual retained hinge

The two ends of a retained hinge have the same presence Boolean in every
propagated component. Hence the nominal first-component selector gives both
faces the same source phase. Adding that common Killing field preserves
the inherited endpoint agreement. No rational propagation is evaluated.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.CanB

/-- The finite selector used by the inherited nominal field. -/
def shiftedPick (comps : List (List (Option (Rat × Q2))))
    (ph : List (Rat × Q2)) (off : Nat → Q2) (q : Nat) : Option (Rat × Q2) :=
  ([0,1,2].find? (fun i => ((comps.getD i []).getD q none).isSome)).map (fun i =>
    let fl := ((comps.getD i []).getD q none).getD (0,(0,0))
    let phi := ph.getD i (0,(0,0))
    (fl.1+phi.1, add2 fl.2 (off i)))

theorem three_map_getD {α : Type} (F : Nat → α) (d : α) (i : Nat) (hi : i<3) :
    ([0,1,2].map F).getD i d=F i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl

/-- Equal component domains force the same first component to be selected. -/
theorem shiftedPick_joint (comps : List (List (Option (Rat × Q2))))
    (ph : List (Rat × Q2)) (off : Nat → Q2) (f g : Nat)
    (hdom : ∀ i, i<3 → ((comps.getD i []).getD f none).isSome=
      ((comps.getD i []).getD g none).isSome)
    (hs : (shiftedPick comps ph off f).isSome=true) :
    ∃ i ff fg, i<3 ∧ (comps.getD i []).getD f none=some ff ∧
      (comps.getD i []).getD g none=some fg ∧
      shiftedPick comps ph off f=some (ff.1+(ph.getD i (0,(0,0))).1, add2 ff.2 (off i)) ∧
      shiftedPick comps ph off g=some (fg.1+(ph.getD i (0,(0,0))).1, add2 fg.2 (off i)) := by
  have he : [0,1,2].find? (fun i => ((comps.getD i []).getD f none).isSome)=
      [0,1,2].find? (fun i => ((comps.getD i []).getD g none).isSome) := by
    apply find?_congr_mem
    intro i hi
    have : i=0 ∨ i=1 ∨ i=2 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hi
    exact hdom i (by omega)
  cases hf : [0,1,2].find? (fun i => ((comps.getD i []).getD f none).isSome) with
  | none =>
    unfold shiftedPick at hs
    rw [hf] at hs
    cases hs
  | some i =>
    have hi : i<3 := by
      have hm := List.mem_of_find?_eq_some hf
      have : i=0 ∨ i=1 ∨ i=2 := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hm
      omega
    have hfs : ((comps.getD i []).getD f none).isSome=true :=
      List.find?_some (p := fun j : Nat => ((comps.getD j []).getD f none).isSome) (a := i) hf
    obtain ⟨ff,hff⟩ := Option.isSome_iff_exists.mp hfs
    have hgs : ((comps.getD i []).getD g none).isSome=true := by rw [← hdom i hi,hff]; rfl
    obtain ⟨fg,hfg⟩ := Option.isSome_iff_exists.mp hgs
    refine ⟨i,ff,fg,hi,hff,hfg,?_,?_⟩
    · unfold shiftedPick
      rw [hf]
      simp only [Option.map_some,hff,Option.getD_some]
    · unfold shiftedPick
      rw [← he,hf]
      simp only [Option.map_some,hfg,Option.getD_some]

/-- Both orientations of a retained hinge occur in the adjacency lists. -/
theorem hinge_adj_both (sel : List (Nat × Nat × (Nat × Nat)))
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈sel) :
    (h.2.1,h.2.2.1,h.2.2.2)∈adjOf sel h.1 ∧
      (h.1,h.2.2.1,h.2.2.2)∈adjOf sel h.2.1 := by
  constructor
  · unfold adjOf
    apply List.mem_filterMap.mpr
    exact ⟨h,hm,by simp⟩
  · unfold adjOf
    apply List.mem_filterMap.mpr
    refine ⟨h,hm,?_⟩
    by_cases he : h.1=h.2.1
    · simp [he]
    · simp [he]

/-- Presence is equal at both ends of each retained hinge, in every root run. -/
theorem propagate_hinge_domain (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat)
    (hb : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (hr : root<1797)
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈sel) :
    ((propagate P H N L sel root).getD h.1 none).isSome=
      ((propagate P H N L sel root).getD h.2.1 none).isSome := by
  have hc := (propagate_closed P H N L sel root hb hr).2
  obtain ⟨ha,hb'⟩ := hinge_adj_both sel h hm
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun hf => hc h.1 hf (h.2.1,h.2.2.1,h.2.2.2) ha,
    fun hg => hc h.2.1 hg (h.1,h.2.2.1,h.2.2.2) hb'⟩

/-- A common rotation and translation add the same field at every point. -/
theorem fieldAt_shift (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (f : Nat) (ff : Rat × Q2) (om : Rat) (tr p : Q2) :
    fieldAt P H N L f (ff.1+om,add2 ff.2 tr) p=
      add2 (fieldAt P H N L f ff p) (add2 tr (scale2 om (J2 p))) := by
  unfold fieldAt
  generalize capS P H N L f p=s
  apply Prod.ext <;> simp only [add2,scale2] <;> grind

theorem fieldAt_common_shift (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (f g : Nat) (ff fg : Rat × Q2) (om : Rat) (tr p : Q2)
    (h : fieldAt P H N L g fg p=fieldAt P H N L f ff p) :
    fieldAt P H N L g (fg.1+om,add2 fg.2 tr) p=
      fieldAt P H N L f (ff.1+om,add2 ff.2 tr) p := by
  rw [fieldAt_shift,fieldAt_shift,h]

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.shiftedPick_joint
#print axioms ConvexUnfolding.SectionJ.Registered.propagate_hinge_domain
#print axioms ConvexUnfolding.SectionJ.Registered.fieldAt_common_shift
