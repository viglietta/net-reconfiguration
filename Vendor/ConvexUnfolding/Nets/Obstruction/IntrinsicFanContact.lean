module

public import ConvexUnfolding.Nets.Obstruction.PolygonBudget
public import ConvexUnfolding.Nets.Obstruction.GapPerturb

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strong contact for a developed fan from its intrinsic angle bound

The lifted sum of its actual counterclockwise sectors records the rotated
last ray, including its half turn. Strict angle defect leaves a common
rational gap, which supplies the geometric checker with closed contact only
at the marked apex.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.IntrinsicFanContact

open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.Strong.FanOrder
open ConvexUnfolding.SectionI.Strong
open AngleAddition (Angle add Before prod)
open AngleComparison (scale halves)
open PolygonBudget (total)
open PolygonAngles (angle)

private theorem monotone (f : Nat → Angle) {i j : Nat} (h : i≤j) : (total f i).halves≤(total f j).halves := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n h ih =>
    rw [total]
    by_cases hu : up (prod (total f n).ray (f n).ray)
    · rw [AngleAddition.add_of_up _ _ hu]; dsimp only; omega
    · rw [AngleAddition.add_of_down _ _ hu]; dsimp only; omega

private theorem envelope (a : Angle) (h : Before a (halves 2)) : a.halves<2 := by
  rcases h with h|⟨_,h⟩
  · exact h
  · have hn := up_nonneg _ a.upper
    change 0 < a.ray.1*0-a.ray.2*1 at h
    grind

theorem prefix_bound (f : Nat → Angle) {i k : Nat} (hi : i≤k)
    (hb : Before (total f k) (halves 2)) : Before (total f i) (halves 2) :=
  Or.inl (Nat.lt_of_le_of_lt (monotone f hi) (envelope _ hb))

private theorem scaled_rotation (s : Rat) (a b c : Rat × Rat) :
    prod (scale s (rot a b)) (rot b c)=scale (s*TriangleAngles.norm b) (rot a c) := by
  unfold prod scale rot cr TriangleAngles.norm
  apply Prod.ext <;> dsimp only <;> grind

private theorem negative_prod (x y : Rat × Rat) : prod (neg x) y=neg (prod x y) := by
  unfold prod neg; apply Prod.ext <;> dsimp only <;> grind

private theorem upper_scale (s : Rat) (hs : 0<s) (v : Rat × Rat) : up (scale s v) ↔ up v := by
  have z : s*v.2=0 ↔ v.2=0 := by rw [Rat.mul_eq_zero]; grind
  unfold scale up
  simp only [Rat.mul_pos_iff_of_pos_left hs,z]

private theorem upper_not_neg (v : Rat × Rat) (h : up (neg v)) : ¬up v := by unfold neg up at *; grind

private theorem rotated_prefix (r : Nat → Rat × Rat) (X : Nat → Angle) (n : Nat)
    (nz : ∀i, i≤n → NZ (r i)) (he : ∀i, i<n → (X i).halves=0 ∧ (X i).ray=rot (r i) (r (i+1)))
    (hn : (total X n).halves<2) :
    ∃s : Rat, 0<s ∧ (total X n).ray=
      (if (total X n).halves=0 then scale s (rot (r 0) (r n)) else neg (scale s (rot (r 0) (r n)))) := by
  induction n with
  | zero =>
    have h : 0<TriangleAngles.norm (r 0) := norm_pos _ (nz _ (by omega))
    have hi := Rat.inv_mul_cancel _ (show TriangleAngles.norm (r 0)≠0 by grind)
    refine ⟨_,Rat.inv_pos.mpr h,?_⟩
    change (1,0)=scale (TriangleAngles.norm (r 0))⁻¹ (rot (r 0) (r 0))
    unfold rot cr scale TriangleAngles.norm at *
    apply Prod.ext <;> dsimp only <;> grind
  | succ n ih =>
    have prev := monotone X (show n≤n+1 by omega)
    obtain ⟨s,hs,eqn⟩ := ih (fun i hi => nz i (by omega)) (fun i hi => he i (by omega)) (by omega)
    have good := he n (by omega)
    have hpos := Rat.mul_pos hs (norm_pos _ (nz n (by omega)))
    refine ⟨s*TriangleAngles.norm (r n),hpos,?_⟩
    rw [total] at hn ⊢
    let v := scale (s*TriangleAngles.norm (r n)) (rot (r 0) (r (n+1)))
    have stepEq : prod (total X n).ray (X n).ray=(if (total X n).halves=0 then v else neg v) := by
      rw [good.2,eqn]
      split <;> first | exact scaled_rotation _ _ _ _ | rw [negative_prod,scaled_rotation]
    by_cases hu : up (prod (total X n).ray (X n).ray)
    · rw [AngleAddition.add_of_up _ _ hu] at hn ⊢
      change prod (total X n).ray (X n).ray=if (total X n).halves+(X n).halves=0 then v else neg v
      rw [good.1,Nat.add_zero]; exact stepEq
    · rw [AngleAddition.add_of_down _ _ hu] at hn ⊢
      dsimp only at hn
      have z : (total X n).halves=0 := by omega
      change neg (prod (total X n).ray (X n).ray)=if (total X n).halves+(X n).halves+1=0 then v else neg v
      rw [ite_eq_right (by omega),stepEq,ite_eq_left z]

/-- A strict intrinsic angle bound produces a single gap point for the entire
actual list of developed fan sectors. -/
theorem gap_of_defect (o : Point Rat) (A : Nat → Point Rat) (k : Nat)
    (hk : 1≤k) (hc : ∀i, i<k → 0<orient o (A i) (A (i+1)))
    (hb : Before (total (fun i => angle o (A i) (A (i+1))) k) (halves 2)) :
    ∃G : Point Rat, G≠o ∧ ∀i, 1≤i → i≤k → ¬(0≤orient o (A (i-1)) G ∧ 0≤orient o G (A i)) := by
  let r := fun i => vsub (A i) o
  let X := fun i => angle o (A i) (A (i+1))
  have hn : (total X k).halves<2 := envelope _ hb
  have hcr (i : Nat) (hi : i<k) : 0<cr (r i) (r (i+1)) := hc i hi
  have nz (i : Nat) (hi : i≤k) : NZ (r i) := by
    cases i with
    | zero => exact (nz_of_cr _ _ (hcr 0 (by omega))).1
    | succ i => exact (nz_of_cr _ _ (hcr i (by omega))).2
  have he (i : Nat) (hi : i<k) : (X i).halves=0 ∧ (X i).ray=rot (r i) (r (i+1)) := by
    unfold X
    rw [PolygonAngles.angle_eq _ _ _ (hc i hi)]
    exact ⟨rfl,rfl⟩
  have cut (i : Nat) (hi : i≤k) : up (rot (r 0) (r i)) ↔ (total X i).halves=0 := by
    obtain ⟨s,hs,e⟩ := rotated_prefix r X i (fun j hj => nz j (by omega)) (fun j hj => he j (by omega))
      (Nat.lt_of_le_of_lt (monotone X hi) hn)
    have hy := (total X i).upper
    rw [e] at hy
    split at hy
    · exact ⟨fun _ => by assumption,fun _ => (upper_scale s hs _).mp hy⟩
    · have no := upper_not_neg _ hy
      constructor
      · intro y; exact False.elim (no ((upper_scale s hs _).mpr y))
      · intro y; contradiction
  obtain ⟨d,hd,hg⟩ := GapPerturb.gap r k nz (by
    intro i hi hj
    by_cases h : (total X (i-1)).halves=0
    · exact Or.inl ((cut _ (by omega)).mpr h)
    · right; intro h1
      have := (cut i hj).mp h1
      have := monotone X (show i-1≤i by omega)
      omega)
  let G : Point Rat := (o.1+d.1,o.2+d.2)
  have vG : vsub G o=d := by unfold G vsub; apply Prod.ext <;> dsimp only <;> grind
  have hG : G≠o := by intro e; rw [e] at vG; unfold NZ vsub at *; grind
  refine ⟨G,hG,fun i hi hj heq => ?_⟩
  rw [orient_cr,orient_cr,vG] at heq
  exact hg i hi hj heq

theorem contact (o : Point Rat) (A : Nat → Point Rat) (k : Nat)
    (hc : ∀i, i<k → 0<orient o (A i) (A (i+1)))
    (hb : Before (total (fun i => angle o (A i) (A (i+1))) k) (halves 2))
    (i j : Nat) (hi : 1≤i) (hij : i+2≤j) (hj : j≤k) (g : Fin 3 → Bool) (hg : g 0=true) :
    ClosedContact.ContactGlued (⟨o,A (i-1), A i⟩ : Triangle Rat) ⟨o,A (j-1), A j⟩ g := by
  obtain ⟨G,hG,hgap⟩ := gap_of_defect o A k (by omega) hc hb
  apply fan_contact o G A k hG _ hgap i j hi hij hj g hg
  intro q hq hk
  change 0<orient o (A (q-1)) (A q)
  have := hc (q-1) (by omega)
  simpa only [show q-1+1=q by omega] using this

end ConvexUnfolding.SectionJ.IntrinsicFanContact

#print axioms ConvexUnfolding.SectionJ.IntrinsicFanContact.contact
