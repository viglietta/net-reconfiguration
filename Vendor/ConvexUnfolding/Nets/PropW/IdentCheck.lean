module

public import ConvexUnfolding.Nets.PropW.FlatBind

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, item 3: the identity half of the touching core (checker and soundness)

Module `ConvexUnfolding.Nets.PropW.IdentCheck`, namespace `ConvexUnfolding.SectionI.PropW.IdentCheck`.

A *core entry* `(s, t, k, sgn, rowmask, chain0, chain1, chain2)` names a touching pair of faces of a flat
layout and an edge axis: the line through edge `k` of face `s`, directed by `±` the edge (`sgn`). The
Boolean `coreOK` checks, in integers, that the axis weakly separates (face `s` on the closed negative side,
`t` on the closed positive side) and that every corner `c` of `t` on the line is either

* marked in `rowmask` (a zero needing a first-order row: W4's part), or
* joined by `chain_c` to a corner of `s`: a sequence of steps, each across a listed hinge between two corners
  carrying the same label.

**`coreOK_sound`**: for every family of triangles `q` (any development) in which the listed hinges are glued
(`HingeGlued`: corners of equal label of the two faces of a hinge coincide), each such unmarked zero corner
of `t` coincides with a corner of `s` in `q`. This is the "identity zero" clause of SL2's `GlueCert`, proved
uniformly for every development.

**`hingeOK_sound`**: every listed hinge is a retained local pair of `e0` (W2's `Ec`, i.e. EXT's
`localPairs e0`).

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.IdentCheck

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.PropW.TreeCert (lk2 shape64 flatten_getD')

abbrev CoreE := Nat × Nat × Nat × Nat × Nat × List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat)

/-- Digit `i` in base `2^24`. -/
def dig (x i : Nat) : Nat := x/2^(24*i)%2^24

def steps (x start len : Nat) : List (Nat × Nat) :=
  (List.range len).map fun r => (dig x (start+r)%2048, dig x (start+r)/2048)

/-- Decoding of a packed core entry (see the reference program). -/
def unpack (x : Nat) : Nat × Nat × Nat × Nat × Nat × List (Nat × Nat) × List (Nat × Nat) × List (Nat × Nat) :=
  let d2 := dig x 2
  let d3 := dig x 3
  (dig x 0, dig x 1, d2%4, d2/4%2, d2/8, steps x 4 (d3%32), steps x (4+d3%32) (d3/32%32),
    steps x (4+d3%32+d3/32%32) (d3/1024))

/-- Component `a` of a triple. -/
def sel {α : Type} (x : α × α × α) (a : Nat) : α := if a=0 then x.1 else if a=1 then x.2.1 else x.2.2

/-- Corner `a` of a triangle. -/
def tcorner (t : Triangle Rat) (a : Nat) : Point Rat := if a=0 then t.a else if a=1 then t.b else t.c

/-- Corner code `x = 3f + a`. -/
def cq (q : Nat → Triangle Rat) (x : Nat) : Point Rat := tcorner (q (x/3)) (x%3)

/-- The hinges are glued in `q`: corners of equal label of the two faces coincide. -/
def HingeGlued (q : Nat → Triangle Rat) (hs : Nat → Nat × Nat × Nat) (nh : Nat) (lab : Nat → Tri3) : Prop :=
  ∀ h, h<nh → ∀ a b, a<3 → b<3 → sel (lab (hs h).1) a=sel (lab (hs h).2.1) b →
    tcorner (q (hs h).1) a=tcorner (q (hs h).2.1) b

def stepOK (hs : Nat → Nat × Nat × Nat) (nh : Nat) (lab : Nat → Tri3) (x : Nat) (st : Nat × Nat) : Bool :=
  decide (st.1<nh) &&
  ((((hs st.1).1==x/3 && (hs st.1).2.1==st.2/3) || ((hs st.1).1==st.2/3 && (hs st.1).2.1==x/3))) &&
  sel (lab (x/3)) (x%3)==sel (lab (st.2/3)) (st.2%3)

def chainOK (hs : Nat → Nat × Nat × Nat) (nh : Nat) (lab : Nat → Tri3) : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | x, st :: rest => stepOK hs nh lab x st && chainOK hs nh lab st.2 rest

def chainEnd : Nat → List (Nat × Nat) → Nat
  | x, [] => x
  | _, st :: rest => chainEnd st.2 rest

theorem step_sound (q : Nat → Triangle Rat) (hs nh lab) (hg : HingeGlued q hs nh lab) (x : Nat) (st : Nat × Nat)
    (h : stepOK hs nh lab x st=true) : cq q x=cq q st.2 := by
  unfold stepOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hlt, hh⟩, hl⟩ := h
  unfold cq
  rcases hh with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := hg st.1 hlt (x%3) (st.2%3) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by rw [e1, e2]; exact hl)
    rw [e1, e2] at this; exact this
  · have := hg st.1 hlt (st.2%3) (x%3) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by rw [e1, e2]; exact hl.symm)
    rw [e1, e2] at this; exact this.symm

theorem chain_sound (q : Nat → Triangle Rat) (hs nh lab) (hg : HingeGlued q hs nh lab) :
    ∀ (ch : List (Nat × Nat)) (x : Nat), chainOK hs nh lab x ch=true → cq q x=cq q (chainEnd x ch)
  | [], x, _ => rfl
  | st :: rest, x, h => by
    simp only [chainOK, Bool.and_eq_true] at h
    rw [step_sound q hs nh lab hg x st h.1, chain_sound q hs nh lab hg rest st.2 h.2]
    rfl

/-- The integer axis of a core entry. -/
def axisOf (pt : Nat → IPt) (face : Nat → Tri3) (e : CoreE) : IPt × IPt :=
  let L := edgeLine pt (face e.1) e.2.2.1
  (if e.2.2.2.1=0 then L.1 else (-L.1.1, -L.1.2), L.2)

def chainOf (e : CoreE) (c : Nat) : List (Nat × Nat) := sel e.2.2.2.2.2 c

def zeroOK (pt : Nat → IPt) (face : Nat → Tri3) (hs : Nat → Nat × Nat × Nat) (nh : Nat) (lab : Nat → Tri3)
    (e : CoreE) (c : Nat) : Bool :=
  !(isd (axisOf pt face e).1 (axisOf pt face e).2 (pt (sel (face e.2.1) c))==0) ||
  (e.2.2.2.2.1/2^c)%2==1 ||
  (chainOK hs nh lab (3*e.2.1+c) (chainOf e c) && chainEnd (3*e.2.1+c) (chainOf e c)/3==e.1)

def coreOK (n : Nat) (pt : Nat → IPt) (face : Nat → Tri3) (hs : Nat → Nat × Nat × Nat) (nh : Nat)
    (lab : Nat → Tri3) (e : CoreE) : Bool :=
  decide (e.1<n) && decide (e.2.1<n) && !(e.1==e.2.1) &&
  decide ((axisOf pt face e).1≠(0,0)) &&
  allLe (axisOf pt face e).1 (axisOf pt face e).2 pt (face e.1) &&
  allGe (axisOf pt face e).1 (axisOf pt face e).2 pt (face e.2.1) &&
  zeroOK pt face hs nh lab e 0 && zeroOK pt face hs nh lab e 1 && zeroOK pt face hs nh lab e 2

theorem sel_lt3 {α : Type} (x : α × α × α) (c : Nat) (P : α → Prop) (h0 : P x.1) (h1 : P x.2.1) (h2 : P x.2.2) :
    P (sel x c) := by
  unfold sel; split
  · exact h0
  · split
    · exact h1
    · exact h2

/-- **Soundness of one core entry.** The axis weakly separates the two faces of the flat layout, and in
every development `q` gluing the hinges, each zero corner of `t` not marked for a row coincides with a
corner of `s`. -/
theorem coreOK_sound (n : Nat) (pt : Nat → IPt) (face : Nat → Tri3) (hs : Nat → Nat × Nat × Nat) (nh : Nat)
    (lab : Nat → Tri3) (e : CoreE) (h : coreOK n pt face hs nh lab e=true) :
    e.1<n ∧ e.2.1<n ∧ e.1≠e.2.1 ∧ (axisOf pt face e).1≠(0,0) ∧
    allLe (axisOf pt face e).1 (axisOf pt face e).2 pt (face e.1)=true ∧
    allGe (axisOf pt face e).1 (axisOf pt face e).2 pt (face e.2.1)=true ∧
    ∀ c, c<3 → isd (axisOf pt face e).1 (axisOf pt face e).2 (pt (sel (face e.2.1) c))=0 →
      (e.2.2.2.2.1/2^c)%2=1 ∨
      ∀ q, HingeGlued q hs nh lab → ∃ d, d<3 ∧ cq q (3*e.1+d)=cq q (3*e.2.1+c) := by
  unfold coreOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, z0⟩, z1⟩, z2⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  intro c hc hz
  have hzc : zeroOK pt face hs nh lab e c=true := by
    rcases (by omega : c=0 ∨ c=1 ∨ c=2) with rfl | rfl | rfl
    · exact z0
    · exact z1
    · exact z2
  unfold zeroOK at hzc
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, beq_iff_eq,
    Bool.and_eq_true] at hzc
  rcases hzc with (hn | hr) | ⟨hch, hend⟩
  · exact absurd hz hn
  · exact Or.inl hr
  · right
    intro q hg
    refine ⟨chainEnd (3*e.2.1+c) (chainOf e c)%3, Nat.mod_lt _ (by decide), ?_⟩
    have := chain_sound q hs nh lab hg _ _ hch
    rw [this]
    unfold cq
    have e1 : (3*e.1+chainEnd (3*e.2.1+c) (chainOf e c)%3)/3=chainEnd (3*e.2.1+c) (chainOf e c)/3 := by omega
    have e2 : (3*e.1+chainEnd (3*e.2.1+c) (chainOf e c)%3)%3=chainEnd (3*e.2.1+c) (chainOf e c)%3 := by omega
    rw [e1, e2]

/-! ### Hinges are retained local pairs of `e0` -/

def hingeOK (hs : Nat → Nat × Nat × Nat) (loc : Nat → Nat) (nh : Nat) : Bool :=
  (List.range nh).all fun h =>
    decide ((hs h).2.2<1798) &&
    (lk2 LocalData.Ec (0,0) (hs h).2.2==(loc (hs h).1, loc (hs h).2.1) ||
     lk2 LocalData.Ec (0,0) (hs h).2.2==(loc (hs h).2.1, loc (hs h).1))

theorem Ec_shape : (shape64 LocalData.Ec && LocalData.Ec.flatten.length==1798)=true := by decide +kernel

theorem hingeOK_sound (hs : Nat → Nat × Nat × Nat) (loc : Nat → Nat) (nh : Nat) (h : hingeOK hs loc nh=true)
    (k : Nat) (hk : k<nh) :
    (loc (hs k).1, loc (hs k).2.1) ∈ Ext.localPairs CanB.e0 ∨
    (loc (hs k).2.1, loc (hs k).1) ∈ Ext.localPairs CanB.e0 := by
  have H := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at H
  have S := Ec_shape
  simp only [Bool.and_eq_true, beq_iff_eq] at S
  rw [LocalComb.localPairs_fast, LocalComb.localFast_eq]
  have hmem : lk2 LocalData.Ec (0,0) (hs k).2.2 ∈ LocalData.Ec.flatten := by
    rw [← flatten_getD' _ S.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some]
    exact List.getElem_mem _
  rcases H.2 with e | e
  · exact Or.inl (e ▸ hmem)
  · exact Or.inr (e ▸ hmem)

end ConvexUnfolding.SectionI.PropW.IdentCheck
