module

public import ConvexUnfolding.Nets.Strong.FanOrder

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A strict rational gap for a fan with a half-open angular cut

The rotated positive horizontal ray belongs to the upper half plane. A
finite rational perturbation immediately clockwise of it gives strict
inequalities even for horizontal boundary rays.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.GapPerturb

open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.Strong.FanOrder

private theorem one (v : Rat × Rat) (hn : NZ v) : ∃ c : Rat, ∀k, c≤k →
    (up v → 0<k*v.2+v.1) ∧ (¬up v → k*v.2+v.1<0) := by
  by_cases h : v.2=0
  · refine ⟨0,fun k _ => ?_⟩
    have hx : v.1≠0 := hn.resolve_right (fun z => z h)
    unfold up
    rw [h]
    grind
  · refine ⟨-v.1*v.2⁻¹+1,fun k hk => ?_⟩
    have ec := Rat.inv_mul_cancel _ h
    have e : (-v.1*v.2⁻¹+1)*v.2+v.1=v.2 := by grind
    have hk' : 0≤k-(-v.1*v.2⁻¹+1) := by grind
    constructor
    · intro hu
      have hv : 0<v.2 := by unfold up at hu; grind
      have := Rat.mul_nonneg hk' (Rat.le_of_lt hv)
      grind
    · intro hu
      have hv : v.2<0 := by unfold up at hu; grind
      have := Rat.mul_nonneg hk' (show 0≤ -v.2 by grind)
      grind

private theorem finite (v : Nat → Rat × Rat) (n : Nat) (hn : ∀i, i<n → NZ (v i)) :
    ∃c : Rat, ∀k, c≤k → ∀i, i<n → (up (v i) → 0<k*(v i).2+(v i).1) ∧
      (¬up (v i) → k*(v i).2+(v i).1<0) := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih (fun i hi => hn i (by omega))
    obtain ⟨d,hd⟩ := one (v n) (hn n (by omega))
    by_cases h : c≤d
    · refine ⟨d,fun k hk i hi => ?_⟩
      by_cases he : i=n
      · subst i; exact hd k hk
      · exact hc k (Rat.le_trans h hk) i (by omega)
    · refine ⟨c,fun k hk i hi => ?_⟩
      by_cases he : i=n
      · subst i; exact hd k (by grind)
      · exact hc k hk i (by omega)

/-- A finite fan whose consecutive rotated rays never cross the half-open cut
has one exact rational direction outside all its closed sectors. -/
theorem gap (r : Nat → Rat × Rat) (n : Nat) (hn : ∀i, i≤n → NZ (r i))
    (hcut : ∀i, 1≤i → i≤n → up (rot (r 0) (r (i-1))) ∨ ¬up (rot (r 0) (r i))) :
    ∃d, NZ d ∧ ∀i, 1≤i → i≤n → ¬(0≤cr (r (i-1)) d ∧ 0≤cr d (r i)) := by
  let a := r 0
  have ha : NZ a := hn 0 (by omega)
  obtain ⟨k,hk⟩ := finite (fun i => rot a (r i)) (n+1) (fun i hi => nz_of_rot _ _ ha (hn i (by omega)))
  let d : Rat × Rat := (k*a.1+a.2,k*a.2-a.1)
  have e (u : Rat × Rat) : cr d u=k*(rot a u).2+(rot a u).1 := by unfold d rot cr; grind
  have hd : NZ d := by
    have h := norm_pos a ha
    have q : cr d a=a.1*a.1+a.2*a.2 := by unfold d cr; grind
    by_cases x : d.1=0
    · right; intro y; unfold cr at q; rw [x,y] at q; grind
    · exact Or.inl x
  refine ⟨d,hd,fun i hi hj he => ?_⟩
  rcases hcut i hi hj with h|h
  · have v := (hk k (Rat.le_refl) (i-1) (by omega)).1 h
    rw [←e] at v
    have q : cr (r (i-1)) d= -cr d (r (i-1)) := by unfold cr; grind
    grind
  · have v := (hk k (Rat.le_refl) i (by omega)).2 h
    rw [←e] at v
    have hle := he.2
    grind

end ConvexUnfolding.SectionJ.GapPerturb

#print axioms ConvexUnfolding.SectionJ.GapPerturb.gap
