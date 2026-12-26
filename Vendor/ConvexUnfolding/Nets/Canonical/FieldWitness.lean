module

public import ConvexUnfolding.Nets.PropW.FieldRun

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Finite table witnesses for the W first-order recurrence

A candidate table is checked one local tree step at a time. A separate
parent-before-child check proves that all parent values are already available.
These checks imply equality with the inherited `Rows.fieldRun`; no field or
row correctness is assumed as new data. This avoids evaluating the nested
function closure of the entire run for every comparison row.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatData

noncomputable section

def readyStep (done : List Nat) (s : Step) : Bool :=
  (decide (sG s = sF s) || done.contains (sF s)) && decide (sFa s < 3) && decide (sFb s < 3)

def readyRun (done : List Nat) : List Step → Bool
  | [] => true
  | s :: ss => readyStep done s && readyRun (sG s :: done) ss

def seenRun (done : List Nat) : List Step → List Nat
  | [] => done
  | s :: ss => seenRun (sG s :: done) ss

def stepWitness (fc : Nat → Tri3) (zf : Step → Point Rat)
    (U : Nat → Nat → Point Rat) (s : Step) : Bool :=
  (List.range 3).all fun k => decide (U (sG s) k =
    newVals (sKa s) (sKb s) (hingeA U s) (hingeB U s)
      (fstep (zS0 fc s) (zf s) (uS fc s) (hingeA U s) (hingeB U s)) k)

def WitnessMatches (U : Nat → Nat → Point Rat) (done : List Nat)
    (V : Nat → Nat → Point Rat) : Prop :=
  ∀ h k, k < 3 → V h k = if h ∈ done then U h k else (0,0)

theorem stepWitness_sound (fc : Nat → Tri3) (zf : Step → Point Rat)
    (U : Nat → Nat → Point Rat) (s : Step) (hc : stepWitness fc zf U s = true)
    (k : Nat) (hk : k < 3) : U (sG s) k =
      newVals (sKa s) (sKb s) (hingeA U s) (hingeB U s)
        (fstep (zS0 fc s) (zf s) (uS fc s) (hingeA U s) (hingeB U s)) k :=
  of_decide_eq_true (List.all_eq_true.mp hc k (List.mem_range.mpr hk))

theorem witness_step (fc : Nat → Tri3) (zf : Step → Point Rat)
    (U V : Nat → Nat → Point Rat) (done : List Nat) (s : Step)
    (hV : WitnessMatches U done V) (hr : readyStep done s = true)
    (hc : stepWitness fc zf U s = true) :
    WitnessMatches U (sG s :: done) (runStep fc zf V s) := by
  simp only [readyStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hr
  obtain ⟨⟨hpar, hfa⟩, hfb⟩ := hr
  have ha : hingeA V s = hingeA U s := by
    unfold hingeA
    by_cases hroot : sG s = sF s
    · simp only [hroot, ite_true]
    · have hp : sF s ∈ done := hpar.resolve_left hroot
      simp only [hroot, ite_false]
      rw [hV _ _ hfa, ite_eq_left hp]
  have hb : hingeB V s = hingeB U s := by
    unfold hingeB
    by_cases hroot : sG s = sF s
    · simp only [hroot, ite_true]
    · have hp : sF s ∈ done := hpar.resolve_left hroot
      simp only [hroot, ite_false]
      rw [hV _ _ hfb, ite_eq_left hp]
  intro h k hk
  by_cases hh : h = sG s
  · subst h
    simp only [runStep, ite_true, List.mem_cons_self, ite_true]
    rw [ha,hb]
    exact (stepWitness_sound fc zf U s hc k hk).symm
  · simp only [runStep, ite_false, List.mem_cons, hh, false_or]
    exact hV h k hk

theorem witness_run (fc : Nat → Tri3) (zf : Step → Point Rat)
    (U : Nat → Nat → Point Rat) (ss : List Step)
    (hc : ∀ s, s ∈ ss → stepWitness fc zf U s = true)
    (done : List Nat) (V : Nat → Nat → Point Rat)
    (hV : WitnessMatches U done V) (hr : readyRun done ss = true) :
    WitnessMatches U (seenRun done ss) (fieldRun fc zf ss V) := by
  induction ss generalizing done V with
  | nil => exact hV
  | cons s ss ih =>
    have hr' : readyStep done s = true ∧ readyRun (sG s :: done) ss = true := by
      simpa only [readyRun, Bool.and_eq_true] using hr
    exact ih (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (sG s :: done)
      (runStep fc zf V s) (witness_step fc zf U V done s hV hr'.1 (hc s (List.mem_cons_self ..))) hr'.2

theorem mem_seenRun (done : List Nat) (ss : List Step) (h : Nat) :
    h ∈ seenRun done ss ↔ h ∈ ss.map sG ∨ h ∈ done := by
  induction ss generalizing done with
  | nil => simp only [seenRun, List.map_nil, List.not_mem_nil, false_or]
  | cons s ss ih =>
    simp only [seenRun, ih, List.map_cons, List.mem_cons]
    constructor <;> intro hh <;> rcases hh with h1 | h2
    · exact Or.inl (Or.inr h1)
    · rcases h2 with h2 | h2
      · exact Or.inl (Or.inl h2)
      · exact Or.inr h2
    · rcases h1 with h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h1
    · exact Or.inr (Or.inr h2)

/-- Local table checks imply the exact inherited run value at every processed face. -/
theorem fieldRun_of_witness (fc : Nat → Tri3) (zf : Step → Point Rat)
    (U : Nat → Nat → Point Rat) (ss : List Step)
    (hr : readyRun [] ss = true)
    (hc : ∀ s, s ∈ ss → stepWitness fc zf U s = true)
    (h k : Nat) (hh : h ∈ ss.map sG) (hk : k < 3) :
    fieldRun fc zf ss zeroF h k = U h k := by
  have hm : WitnessMatches U [] zeroF := by
    intro h k hk
    simp only [zeroF, List.not_mem_nil, ite_false]
  have hd := witness_run fc zf U ss hc [] zeroF hm hr h k hk
  rw [ite_eq_left ((mem_seenRun [] ss h).mpr (Or.inl hh))] at hd
  exact hd

theorem rowC_congr_bounded (fc : Nat → Tri3) (U V : Nat → Nat → Point Rat)
    (n c : Nat) (ha : dA c < n) (hb : dB c < n)
    (he : ∀ h k, h < n → k < 3 → U h k = V h k) : rowC fc U c = rowC fc V c := by
  have haf : (if dAf c = 0 then dA c else dB c) < n := by split <;> assumption
  have hi : dI c < 3 := Nat.mod_lt _ (by decide)
  have hj : dJ c < 3 := Nat.mod_lt _ (by decide)
  have hk : dK c < 3 := Nat.mod_lt _ (by decide)
  have hk' : (dK c+1)%3 < 3 := Nat.mod_lt _ (by decide)
  unfold rowC rowVal
  rw [he _ _ haf hk',he _ _ haf hk,he _ _ hb hj,he _ _ ha hi]

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.fieldRun_of_witness
#print axioms ConvexUnfolding.SectionJ.Canonical.rowC_congr_bounded
