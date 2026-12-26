module

public import ConvexUnfolding.Nets.TheoremT.SourcePhaseBounds
public import ConvexUnfolding.Nets.Tables.FieldPhase

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sensitivity of the existing exterior field and rows to source aggregates

Only the source phase changes. The actual inherited propagation, first-defined
component selection, cap corrections, layout, heights and row direction are
retained. No component traversal or rational field table is evaluated.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
  ConvexUnfolding.SectionC.CircuitBounds

/-- The fixed root geometry needed by the quantitative comparison. -/
def RootBounds (P : Nat → Q2) (O : Q2) : Prop :=
  Box O 2 ∧ Box (P 0) 2 ∧ Box (P 2) 2 ∧
    ∀ i, i=0 ∨ i=2 →
      Bounded (tri3 (bary P O) i) 1 ∧
      Bounded (tri3 (bary P (1,0)) i-tri3 (bary P (0,0)) i) 2 ∧
      Bounded (tri3 (bary P (0,1)) i-tri3 (bary P (0,0)) i) 2

theorem fieldAt_phase_difference (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (f : Nat) (ff phi psi : Rat × Q2) (off p : Q2) :
    sub2 (fieldAt P H N L f (ff.1+phi.1,add2 ff.2 (sub2 phi.2 off)) p)
      (fieldAt P H N L f (ff.1+psi.1,add2 ff.2 (sub2 psi.2 off)) p)=
      sub2 (phaseAt phi p) (phaseAt psi p) := by
  rw [SectionJ.Registered.fieldAt_shift,SectionJ.Registered.fieldAt_shift]
  unfold phaseAt
  apply Prod.ext <;> simp only [add2,sub2] <;> grind

/-- The selector is independent of the phases. A missing component contributes
zero error; otherwise exactly one of the three phase differences remains. -/
theorem nvWith_phase_difference (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (lp : Nat → Q2) (prop : Nat → List (Option (Rat × Q2)))
    (ph ph' : List (Rat × Q2)) (cs : Nat → Q2 → Q2) (q k : Nat) :
    let p := lp ((triList (lface L q)).getD k 0)
    let v := nvWith lp prop ph cs (fieldAt P H N L) L q k
    let w := nvWith lp prop ph' cs (fieldAt P H N L) L q k
    sub2 v w=(0,0) ∨ ∃ i, i<3 ∧ sub2 v w=
      sub2 (phaseAt (ph.getD i (0,(0,0))) p) (phaseAt (ph'.getD i (0,(0,0))) p) := by
  dsimp only
  unfold nvWith
  dsimp only
  generalize hf : [0,1,2].find? _=r
  cases r with
  | none =>
    left
    simp only [Option.map_none,Option.getD_none,sub2,Rat.sub_self]
  | some i =>
    right
    have hi : i<3 := by
      have hm := List.mem_of_find?_eq_some hf
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      omega
    refine ⟨i,hi,?_⟩
    simp only [Option.map_some,Option.getD_some]
    exact fieldAt_phase_difference P H N L q _ _ _ _ _

theorem nvWith_phase_bound (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (lp : Nat → Q2) (prop : Nat → List (Option (Rat × Q2)))
    (ph ph' : List (Rat × Q2)) (cs : Nat → Q2 → Q2) (q k : Nat) (B : Rat) (hB : 0≤B)
    (he : ∀ i, i<3 →
      Box (sub2 (phaseAt (ph.getD i (0,(0,0))) (lp ((triList (lface L q)).getD k 0)))
        (phaseAt (ph'.getD i (0,(0,0))) (lp ((triList (lface L q)).getD k 0)))) B) :
    Box (sub2 (nvWith lp prop ph cs (fieldAt P H N L) L q k)
      (nvWith lp prop ph' cs (fieldAt P H N L) L q k)) B := by
  rcases nvWith_phase_difference P H N L lp prop ph ph' cs q k with hz|⟨i,hi,heq⟩
  · rw [hz]
    exact box_zero B hB
  · rw [heq]
    exact he i hi

/-- The inherited nominal field pipeline, with actual source aggregates. -/
def sourceValue (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (s0 s : Rat) (m0 m : Q2) (q k : Nat) : Q2 :=
  let L := layoutOf P N e
  let lp := lP P N L
  nvWith lp (propagate P H N L (selectedHinges N e L))
    (sourcePhases lp s0 s m0.1 m0.2 m.1 m.2) (capS P H N L) (fieldAt P H N L) L q k

theorem sourceValue_nominal (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (nu : Rat) (O : Q2) (q k : Nat) :
    sourceValue P H N e nu (3*nu) (scale2 nu O) (scale2 (3*nu) O) q k=
      nominalValue P H nu O N e q k := rfl

theorem sourceValue_error (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (s0 s nu E : Rat) (m0 m O : Q2) (q k : Nat)
    (hE : 0≤E) (hs0 : Bounded (s0-nu) E) (hs : Bounded (s-3*nu) E)
    (hm0 : Box (sub2 m0 (scale2 s0 O)) (E/4)) (hm : Box (sub2 m (scale2 s O)) (E/4))
    (hr : RootBounds (lP P N (layoutOf P N e)) O)
    (hp : Box (lP P N (layoutOf P N e) ((triList (lface (layoutOf P N e) q)).getD k 0)) 4) :
    Box (sub2 (sourceValue P H N e s0 s m0 m q k) (nominalValue P H nu O N e q k)) (19*E) := by
  rw [nominalValue_eq]
  unfold sourceValue
  dsimp only
  apply nvWith_phase_bound
  · grind
  · intro i hi
    exact phase_difference_bound _ s0 s nu E m0 m O _ hE hs0 hs hm0 hm
      (fun j hj => (hr.2.2.2 j hj).1)
      (fun j hj => (hr.2.2.2 j hj).2.1)
      (fun j hj => (hr.2.2.2 j hj).2.2)
      hr.1 hp hr.2.1 hr.2.2.1 i hi

/-- A finite row evaluated with actual aggregates and the inherited field. -/
def sourceRow (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (s0 s : Rat) (m0 m : Q2) (f g : Nat) (r : Row) : Rat :=
  det2 r.2.2 (sub2 (sourceValue P H N e s0 s m0 m g r.2.1)
    (sourceValue P H N e s0 s m0 m f r.1))

theorem row_difference (d vf vg wf wg : Q2) :
    det2 d (sub2 vg vf)-det2 d (sub2 wg wf)=
      det2 d (sub2 (sub2 vg wg) (sub2 vf wf)) := by
  unfold det2 sub2
  grind

/-- Quantitative AMB 6.10 row comparison for the actual aggregate-field model.
The sharper inherited mass bound makes `608E` sufficient. -/
theorem sourceRow_error (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (s0 s nu E : Rat) (m0 m O : Q2) (f g : Nat) (r : Row)
    (hE : 0≤E) (hs0 : Bounded (s0-nu) E) (hs : Bounded (s-3*nu) E)
    (hm0 : Box (sub2 m0 (scale2 s0 O)) (E/4)) (hm : Box (sub2 m (scale2 s O)) (E/4))
    (hr : RootBounds (lP P N (layoutOf P N e)) O)
    (hf : Box (lP P N (layoutOf P N e) ((triList (lface (layoutOf P N e) f)).getD r.1 0)) 4)
    (hg : Box (lP P N (layoutOf P N e) ((triList (lface (layoutOf P N e) g)).getD r.2.1 0)) 4)
    (hd : Box r.2.2 8) :
    Bounded (sourceRow P H N e s0 s m0 m f g r-rowValue P H nu O N e f g r) (608*E) := by
  have hleft := sourceValue_error P H N e s0 s nu E m0 m O f r.1 hE hs0 hs hm0 hm hr hf
  have hright := sourceValue_error P H N e s0 s nu E m0 m O g r.2.1 hE hs0 hs hm0 hm hr hg
  unfold sourceRow rowValue
  rw [row_difference]
  have h := det_box _ _ _ _ hd (box_sub _ _ _ _ hright hleft)
  have he : (2:Rat)*8*(19*E+19*E)=608*E := by grind
  rw [he] at h
  exact h

theorem sourceRow_error_strict (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (s0 s nu E : Rat) (m0 m O : Q2) (f g : Nat) (r : Row)
    (hE : 0<E) (hs0 : Bounded (s0-nu) E) (hs : Bounded (s-3*nu) E)
    (hm0 : Box (sub2 m0 (scale2 s0 O)) (E/4)) (hm : Box (sub2 m (scale2 s O)) (E/4))
    (hr : RootBounds (lP P N (layoutOf P N e)) O)
    (hf : Box (lP P N (layoutOf P N e) ((triList (lface (layoutOf P N e) f)).getD r.1 0)) 4)
    (hg : Box (lP P N (layoutOf P N e) ((triList (lface (layoutOf P N e) g)).getD r.2.1 0)) 4)
    (hd : Box r.2.2 8) :
    -(8192*E)<sourceRow P H N e s0 s m0 m f g r-rowValue P H nu O N e f g r ∧
      sourceRow P H N e s0 s m0 m f g r-rowValue P H nu O N e f g r<8192*E := by
  have h := sourceRow_error P H N e s0 s nu E m0 m O f g r (Rat.le_of_lt hE) hs0 hs hm0 hm hr hf hg hd
  unfold Bounded at h
  grind

#print axioms nvWith_phase_difference
#print axioms sourceRow_error
#print axioms sourceRow_error_strict
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
