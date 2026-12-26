module

public import ConvexUnfolding.Nets.Tables.CapSlotSum

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Local canonical slot recurrences determine actual propagated fields

This generic consumer takes nine local recurrences and zero root values. It
identifies the field produced by the unchanged Ext.propagate implementation.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI

theorem newField_two_points (uf : Q2 → Q2) (cs : Nat → Q2 → Q2)
    (lp : Nat → Q2) (g a b : Nat) (pa pb : Q2)
    (ha : lp a=pa) (hb : lp b=pb) :
    newField uf cs lp (g,a,b)=
      newField uf cs (fun k => if k=0 then pa else pb) (g,0,1) := by
  unfold newField
  rw [ha,hb]
  rfl

theorem newField_slotValue_congr (cs ds : Nat → Q2 → Q2)
    (F : Nat → Rat × Q2) (lp : Nat → Q2) (f : Nat) (gab : Nat × Nat × Nat)
    (hf : ∀ p, cs f p=ds f p) (hg : ∀ p, cs gab.1 p=ds gab.1 p) :
    newField (slotValue cs F f) cs lp gab=
      newField (slotValue ds F f) ds lp gab := by
  have he : slotValue cs F f=slotValue ds F f := by
    funext p
    unfold slotValue
    rw [hf p]
  rw [he]
  unfold newField
  rw [hg (lp gab.2.1),hg (sub2 (lp gab.2.2) (lp gab.2.1))]

theorem adjOf_both_lt (sel : List (Nat × Nat × (Nat × Nat)))
    (hb : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797)
    (f : Nat) (gab : Nat × Nat × Nat) (hg : gab∈adjOf sel f) :
    f<1797 ∧ gab.1<1797 := by
  rcases gab with ⟨g,a,b⟩
  obtain ⟨h,hh,_,hor⟩ := mem_adjOf sel f g a b hg
  have hs := hb h hh
  rcases hor with ⟨hf,hg⟩|⟨hf,hg⟩
  · simpa only [hf,hg] using hs
  · simpa only [hf,hg] using And.intro hs.2 hs.1

theorem sumField_zero : ∀ n, sumField n (fun _ => (0,(0,0)))=(0,(0,0))
  | 0 => rfl
  | n+1 => by
    rw [sumField,sumField_zero n]
    simp only [slotAdd,add2,Rat.add_zero]

def weightedField (F : Nat → Nat → Rat × Q2) (t : Nat → Rat) (q : Nat) : Rat × Q2 :=
  sumField 9 (fun s => slotScale (slotWeight t s) (F s q))

theorem weightedField_zero (F : Nat → Nat → Rat × Q2) (t : Nat → Rat) (q : Nat)
    (h : ∀ s, s<9 → F s q=(0,(0,0))) : weightedField F t q=(0,(0,0)) := by
  unfold weightedField
  calc
    _ = sumField 9 (fun _ => (0,(0,0))) := by
      apply sumField_congr
      intro s hs
      rw [h s hs]
      simp only [slotScale,scale2,Rat.mul_zero]
    _ = _ := sumField_zero 9

theorem canonical_weighted_recurrence (F : Nat → Nat → Rat × Q2) (t : Nat → Rat)
    (f : Nat) (gab : Nat × Nat × Nat) (hf : f<1797) (hg : gab.1<1797)
    (h : ∀ s, s<9 →
      newField (slotValue (canonicalCapSlot s) (F s) f) (canonicalCapSlot s)
        (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)) gab=F s gab.1) :
    newField
      (fieldAt CanB.footP (baseHeight 1 t) 1 (layoutOf CanB.footP 1 CanB.e0)
        f (weightedField F t f))
      (capS CanB.footP (baseHeight 1 t) 1 (layoutOf CanB.footP 1 CanB.e0))
      (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)) gab=weightedField F t gab.1 := by
  change newField
    (slotValue (capS CanB.footP (baseHeight 1 t) 1 (layoutOf CanB.footP 1 CanB.e0))
      (weightedField F t) f) _ _ _=_
  rw [newField_slotValue_congr _
    (fun q p => sumPoint 9 (fun s => scale2 (slotWeight t s) (canonicalCapSlot s q p)))
    (weightedField F t) _ f gab
    (canonical_capS_weighted_slots f hf t) (canonical_capS_weighted_slots gab.1 hg t)]
  exact newField_weighted_slots 9 (slotWeight t) canonicalCapSlot F _ f gab h

theorem canonical_propagate_from_slots (F : Nat → Nat → Rat × Q2) (t : Nat → Rat)
    (root : Nat) (hr : root<1797)
    (hroot : ∀ s, s<9 → F s root=(0,(0,0)))
    (hrec : ∀ f gab,
      gab∈adjOf (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) f →
      ∀ s, s<9 →
        newField (slotValue (canonicalCapSlot s) (F s) f) (canonicalCapSlot s)
          (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)) gab=F s gab.1)
    (q : Nat) (v : Rat × Q2)
    (hv : (propagate CanB.footP (baseHeight 1 t) 1 (layoutOf CanB.footP 1 CanB.e0)
      (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) root).getD q none=some v) :
    v=weightedField F t q := by
  apply propagate_from_local CanB.footP (baseHeight 1 t) 1
    (layoutOf CanB.footP 1 CanB.e0)
    (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) (weightedField F t)
    (selectedHinges_faces 1 CanB.e0 _) _ root hr (weightedField_zero F t root hroot) q v hv
  intro f gab hm
  have hb := adjOf_both_lt _ (selectedHinges_faces 1 CanB.e0 _) f gab hm
  exact canonical_weighted_recurrence F t f gab hb.1 hb.2 (hrec f gab hm)

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.canonical_propagate_from_slots
