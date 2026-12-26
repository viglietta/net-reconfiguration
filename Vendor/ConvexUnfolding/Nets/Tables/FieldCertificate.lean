module

public import ConvexUnfolding.Nets.Tables.HeightSlots
public import ConvexUnfolding.Nets.Heights.Retained

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Local witnesses for the literal exterior propagation

A field table is validated by local hinge recurrences and the root value.
These checks imply agreement with every value produced by Ext.propagate.
The proof does not reduce a concrete propagation or assume its output table.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext

def fieldMatches (F : Nat → Rat × Q2) (fs : List (Option (Rat × Q2))) : Prop :=
  ∀ q v, fs.getD q none=some v → v=F q

def fieldStateMatches (F : Nat → Rat × Q2) (st : PSt) : Prop :=
  st.1.length=1797 ∧ fieldMatches F st.1 ∧ ∀ g, g∈st.2 → (st.1.getD g none).isSome

theorem fieldMatches_step (F : Nat → Rat × Q2) (uf : Q2 → Q2)
    (cs : Nat → Q2 → Q2) (lp : Nat → Q2) (st : PSt) (hs : fieldStateMatches F st)
    (gab : Nat × Nat × Nat) (hg : gab.1<1797)
    (hn : newField uf cs lp gab=F gab.1) :
    fieldStateMatches F (stepWith uf cs lp st gab) := by
  rw [stepWith_cases]
  split
  · exact hs
  · refine ⟨by simp only [List.length_set]; exact hs.1,?_,?_⟩
    · intro q v hv
      rw [getD_set_opt] at hv
      split at hv
      · rename_i hq
        have he : newField uf cs lp gab=v := Option.some.inj hv
        rw [←he,hn,hq.1]
      · exact hs.2.1 q v hv
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · rw [getD_set_opt,ite_pos' _ _ ⟨rfl,by rw [hs.1]; exact hg⟩]
        rfl
      · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (hs.2.2 q hq)
        rw [getD_set_opt]
        split
        · rfl
        · rw [hv]
          rfl

theorem fieldMatches_fold (F : Nat → Rat × Q2) (uf : Q2 → Q2)
    (cs : Nat → Q2 → Q2) (lp : Nat → Q2) :
    ∀ (l : List (Nat × Nat × Nat)) (st : PSt), fieldStateMatches F st →
      (∀ gab, gab∈l → gab.1<1797 ∧ newField uf cs lp gab=F gab.1) →
      fieldStateMatches F (l.foldl (stepWith uf cs lp) st)
  | [], _, hs, _ => hs
  | gab::l, st, hs, hl => by
    rw [List.foldl_cons]
    exact fieldMatches_fold F uf cs lp l _
      (fieldMatches_step F uf cs lp st hs gab (hl gab (by simp)).1 (hl gab (by simp)).2)
      (fun gab h => hl gab (by simp [h]))

theorem fieldMatches_propStep (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (F : Nat → Rat × Q2)
    (hb : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797)
    (hc : ∀ f gab, gab∈adjOf sel f →
      newField (fieldAt P H N L f (F f)) (capS P H N L) (lP P N L) gab=F gab.1)
    (st : PSt) (hs : fieldStateMatches F st) :
    fieldStateMatches F (propStep P H N L sel st) := by
  cases hst : st.2 with
  | nil => rw [propStep_nil P H N L sel st hst]; exact hs
  | cons f rest =>
    rw [propStep_cons P H N L sel st f rest hst]
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (hs.2.2 f (by rw [hst]; simp))
    rw [hv,Option.getD_some,hs.2.1 f v hv]
    apply fieldMatches_fold F _ _ _ (adjOf sel f) (st.1,rest)
    · exact ⟨hs.1,hs.2.1,fun g hg => hs.2.2 g (by rw [hst]; simp [hg])⟩
    · intro gab hg
      exact ⟨adjOf_lt sel hb f gab hg,hc f gab hg⟩

theorem fieldMatches_init (F : Nat → Rat × Q2) (root : Nat)
    (hr : root<1797) (hF : F root=(0,(0,0))) :
    fieldStateMatches F ((List.replicate 1797 none).set root (some (0,(0,0))),[root]) := by
  refine ⟨by simp only [List.length_set,List.length_replicate],?_,?_⟩
  · intro q v hv
    rw [getD_set_opt] at hv
    split at hv
    · rename_i hq
      have he := Option.some.inj hv
      rw [←he,←hq.1,hF]
    · rw [List.getD_eq_getElem?_getD,List.getElem?_replicate] at hv
      split at hv <;> simp at hv
  · intro g hg
    have he : g=root := by simpa using hg
    rw [he,getD_set_opt,ite_pos' _ _ ⟨rfl,by rw [List.length_replicate]; exact hr⟩]
    rfl

/-- A bounded collection of local recurrence checks determines all produced values. -/
theorem propagate_from_local (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (F : Nat → Rat × Q2)
    (hb : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797)
    (hc : ∀ f gab, gab∈adjOf sel f →
      newField (fieldAt P H N L f (F f)) (capS P H N L) (lP P N L) gab=F gab.1)
    (root : Nat) (hr : root<1797) (hF : F root=(0,(0,0)))
    (q : Nat) (v : Rat × Q2) (hv : (propagate P H N L sel root).getD q none=some v) :
    v=F q := by
  have hs := iterN_inv (propStep P H N L sel) (fieldStateMatches F)
    (fieldMatches_propStep P H N L sel F hb hc) 1798 _ (fieldMatches_init F root hr hF)
  exact hs.2.1 q v hv

def hingeFieldCheck (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (F : Nat → Rat × Q2) (h : Nat × Nat × (Nat × Nat)) : Bool :=
  decide (newField (fieldAt P H N L h.1 (F h.1)) (capS P H N L) (lP P N L)
    (h.2.1,h.2.2.1,h.2.2.2)=F h.2.1) &&
  decide (newField (fieldAt P H N L h.2.1 (F h.2.1)) (capS P H N L) (lP P N L)
    (h.1,h.2.2.1,h.2.2.2)=F h.1)

theorem hingeFieldCheck_sound (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (F : Nat → Rat × Q2)
    (hc : ∀ h, h∈sel → hingeFieldCheck P H N L F h=true) :
    ∀ f gab, gab∈adjOf sel f →
      newField (fieldAt P H N L f (F f)) (capS P H N L) (lP P N L) gab=F gab.1 := by
  intro f ⟨g,a,b⟩ hg
  obtain ⟨h,hh,he,hor⟩ := mem_adjOf sel f g a b hg
  have hs := hc h hh
  unfold hingeFieldCheck at hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
  have ha : h.2.2.1=a := congrArg Prod.fst he
  have hb : h.2.2.2=b := congrArg Prod.snd he
  rcases hor with ⟨hf,hg⟩|⟨hf,hg⟩
  · simpa only [hf,hg,ha,hb] using hs.1
  · simpa only [hf,hg,ha,hb] using hs.2

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.propagate_from_local
#print axioms ConvexUnfolding.SectionJ.Registered.hingeFieldCheck_sound
