module

public import ConvexUnfolding.Nets.Canonical.X1FlatData
public import ConvexUnfolding.Nets.Canonical.X1Parts

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): checkers for the recorded flat layout of `e0`

Definitions:

* `triL q`: the recorded layout triangle of face `q` (`X1FlatData`), as EXT's `x1Of` forms it
  (`(triList face).map point`);
* `sepB aa bb`: a strict bounding-box gap on the `x` or the `y` axis (comparisons only);
* `rowOf`, `expectC`: the expected contact rebuilt from the small integer codes of the data
  (corner indices, owner triangle, edge, sign): the axis is `±(edge k of the owner triangle)`,
  exactly as EXT's `classifyPair` builds it;
* `contactEqB`: Boolean equality of contacts; `candCheck g cs`, `candCheck1 c`: candidates are classified by EXT's
  `classifyPair` exactly as expected.

Proved here: `sepB_disjoint` (a box gap gives `classifyPair = .disjoint`, via `classify_box_x/y`)
and `contactEqB_sound`. The kernel checks themselves are in `X1FlatCand0..20` and `X1Flat`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (lk)

/-- The recorded layout triangle of face `q`. -/
def triL (q : Nat) : List Q2 := (triList (lk 64 facesC (0,0,0) q)).map (fun i => lk 64 ptsC (0,0) i)

/-- A strict bounding-box gap on the `x` or the `y` axis. -/
def sepB (aa bb : List Q2) : Bool :=
  decide (maxL (aa.map Prod.fst)<minL (bb.map Prod.fst)) || decide (maxL (bb.map Prod.fst)<minL (aa.map Prod.fst)) ||
  decide (maxL (aa.map Prod.snd)<minL (bb.map Prod.snd)) || decide (maxL (bb.map Prod.snd)<minL (aa.map Prod.snd))

theorem gap_pos (a b c d : Rat) (h : b<a ∨ d<c) : 0<max (a-b) (c-d) := by
  rw [Rat.max_def]
  split <;> grind

/-- **A strict box gap gives `.disjoint`.** -/
theorem sepB_disjoint (aa bb : List Q2) (h : sepB aa bb=true) : classifyPair aa bb=.disjoint := by
  unfold sepB at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((h|h)|h)|h
  · exact classify_box_x aa bb (gap_pos _ _ _ _ (Or.inl h))
  · exact classify_box_x aa bb (gap_pos _ _ _ _ (Or.inr h))
  · exact classify_box_y aa bb (gap_pos _ _ _ _ (Or.inl h))
  · exact classify_box_y aa bb (gap_pos _ _ _ _ (Or.inr h))

/-- The row of a code `(corner_a, corner_b, owner, edge k, sign > 0)`. -/
def rowOf (aa bb : List Q2) (c : Nat × Nat × Nat × Nat × Bool) : Row :=
  let t := if c.2.2.1=0 then aa else bb
  let k := c.2.2.2.1
  (c.1, c.2.1, scale2 (if c.2.2.2.2 then 1 else -1) (sub2 (t.getD ((k+1)%3) (0,0)) (t.getD k (0,0))))

/-- The expected contact: kind `0` disjoint, `1` shared point, `2` shared edge. -/
def expectC (aa bb : List Q2) (kind : Nat) (rs : List (Nat × Nat × Nat × Nat × Bool)) : Contact :=
  if kind=0 then .disjoint else if kind=1 then .point (rs.map (rowOf aa bb)) else .edge (rs.map (rowOf aa bb))

def rowsEqB : List Row → List Row → Bool
  | [], [] => true
  | r::rs, s::ss => r.1==s.1 && r.2.1==s.2.1 && decide (r.2.2=s.2.2) && rowsEqB rs ss
  | _, _ => false

def contactEqB : Contact → Contact → Bool
  | .disjoint, .disjoint => true
  | .point r, .point s => rowsEqB r s
  | .edge r, .edge s => rowsEqB r s
  | _, _ => false

/-- Every candidate of the B face `g` is classified exactly as expected. -/
def candCheck (g : Nat) (cs : List (Nat × Nat × List (Nat × Nat × Nat × Nat × Bool))) : Bool :=
  cs.all (fun c => contactEqB (classifyPair (triL c.1) (triL g)) (expectC (triL c.1) (triL g) c.2.1 c.2.2))

/-- One candidate pair `(g, f, kind, rows)` is classified exactly as expected. -/
def candCheck1 (c : Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) : Bool :=
  contactEqB (classifyPair (triL c.2.1) (triL c.1)) (expectC (triL c.2.1) (triL c.1) c.2.2.1 c.2.2.2)

theorem rowsEqB_sound : ∀ (r s : List Row), rowsEqB r s=true → r=s
  | [], [], _ => rfl
  | r::rs, s::ss, h => by
    unfold rowsEqB at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hr : r=s := by
      obtain ⟨a, b, c⟩ := r
      obtain ⟨a', b', c'⟩ := s
      simp only [] at h1 h2 h3
      rw [h1, h2, h3]
    rw [hr, rowsEqB_sound rs ss h4]
  | [], _::_, h => by unfold rowsEqB at h; cases h
  | _::_, [], h => by unfold rowsEqB at h; cases h

theorem contactEqB_sound (c d : Contact) (h : contactEqB c d=true) : c=d := by
  cases c <;> cases d <;> (unfold contactEqB at h) <;> (try cases h) <;> (try rfl)
  · rw [rowsEqB_sound _ _ h]
  · rw [rowsEqB_sound _ _ h]

theorem candCheck_spec (g : Nat) (cs : List (Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)))
    (h : candCheck g cs=true) (c : Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) (hc : c∈cs) :
    classifyPair (triL c.1) (triL g)=expectC (triL c.1) (triL g) c.2.1 c.2.2 :=
  contactEqB_sound _ _ (List.all_eq_true.mp h c hc)

theorem candCheck1_spec (l : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)))
    (h : l.all candCheck1=true) (c : Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) (hc : c∈l) :
    classifyPair (triL c.2.1) (triL c.1)=expectC (triL c.2.1) (triL c.1) c.2.2.1 c.2.2.2 :=
  contactEqB_sound _ _ (List.all_eq_true.mp h c hc)

end ConvexUnfolding.SectionI.CanB
