module

public import ConvexUnfolding.Nets.Strong.FanOrder

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Cyclic order for a chain of supporting edges

If every other vertex is on one strict side of each consecutive edge,
the orientation of the first triple fixes that of every ordered triple,
including triples separated by several edges. The closing chord is
therefore a supporting edge of the selected subpolygon.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.PolygonOrdering

open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.Strong.FanOrder (rot vsub cr up NZ norm_pos cr_rot up_trans)

def SameSide (P : Nat → Point Rat) (n : Nat) : Prop :=
  ∀i, i+1<n → ∀j k, j<n → k<n → j≠i → j≠i+1 → k≠i → k≠i+1 →
    0<orient (P i) (P (i+1)) (P j) * orient (P i) (P (i+1)) (P k)

def LeftEdges (P : Nat → Point Rat) (n : Nat) : Prop :=
  ∀i, i+1<n → ∀j, j<n → j≠i → j≠i+1 → 0<orient (P i) (P (i+1)) (P j)

private theorem cyc (p q r : Point Rat) : orient p q r=orient q r p := by unfold orient; grind

theorem left_of_support (P : Nat → Point Rat) (n : Nat) (hn : 2<n) (hs : SameSide P n)
    (h0 : 0<orient (P 0) (P 1) (P 2)) : LeftEdges P n := by
  have chain (i : Nat) (hi : i+2<n) : 0<orient (P i) (P (i+1)) (P (i+2)) := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have old := ih (by omega)
      rw [cyc] at old
      have hp := hs (i+1) (by omega) i (i+3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      exact (Rat.mul_pos_iff_of_pos_left old).mp hp
  intro i hi j hj hji hjn
  cases i with
  | zero =>
    have hp := hs 0 hi 2 j hn hj (by decide) (by decide) hji hjn
    exact (Rat.mul_pos_iff_of_pos_left h0).mp hp
  | succ i =>
    have old := chain i (by omega)
    rw [cyc] at old
    have hp := hs (i+1) hi i j (by omega) hj (by omega) (by omega) hji hjn
    exact (Rat.mul_pos_iff_of_pos_left old).mp hp

/-- Every triple of distinct sites in increasing order turns left. -/
theorem increasing_triples (P : Nat → Point Rat) (n : Nat) (hleft : LeftEdges P n)
    (i j k : Nat) (hij : i<j) (hjk : j<k) (hk : k<n) : 0<orient (P i) (P j) (P k) := by
  by_cases hj0 : j=i+1
  · subst j
    exact hleft i (by omega) k hk (by omega) (by omega)
  let d := vsub (P (i+1)) (P i)
  let a := fun t => rot d (vsub (P t) (P i))
  have nz : NZ d := by
    have h := hleft i (by omega) j (by omega) (by omega) (by omega)
    change 0<d.1*((P j).2-(P i).2)-d.2*((P j).1-(P i).1) at h
    apply Classical.byContradiction
    intro z
    unfold NZ at z
    have hx : d.1=0 := by grind
    have hy : d.2=0 := by grind
    rw [hx,hy] at h
    grind
  have hp := norm_pos d nz
  have up_a (t : Nat) (hlt : i+1<t) (ht : t<n) : up (a t) :=
    Or.inl (hleft i (by omega) t ht (by omega) (by omega))
  have adj (t : Nat) (hlt : i+1<t) (ht : t+1<n) : 0<cr (a t) (a (t+1)) := by
    unfold a
    rw [cr_rot]
    apply Rat.mul_pos hp
    have h := hleft t ht i (by omega) (by omega) (by omega)
    rw [cyc,cyc] at h
    exact h
  have grow (t : Nat) (hjt : j<t) (ht : t<n) : 0<cr (a j) (a t) := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases he : j=t
      · subst t
        exact adj j (by omega) ht
      · exact up_trans _ _ _ (up_a j (by omega) (by omega)) (up_a t (by omega) (by omega))
          (up_a (t+1) (by omega) ht) (ih (by omega) (by omega)) (adj t (by omega) ht)
  have result := grow k hjk hk
  unfold a at result
  rw [cr_rot] at result
  exact (Rat.mul_pos_iff_of_pos_left hp).mp result

end ConvexUnfolding.SectionJ.PolygonOrdering

#print axioms ConvexUnfolding.SectionJ.PolygonOrdering.increasing_triples
