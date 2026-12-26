module

public import ConvexUnfolding.Nets.Canonical.PerturbGradient

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The combined gradient-to-strain bound with abstract constants

The algebra is proved before instantiating the large dyadic geometry bound.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.PropW

theorem strain_gradient_lip (P : Nat → Q2) (H K : Nat → Rat) (f : Nat × Nat × Nat)
    (d B : Rat)
    (hh : (H f.1).abs≤5 ∧ (H f.2.1).abs≤5 ∧ (H f.2.2).abs≤5)
    (hk : (K f.1).abs≤5 ∧ (K f.2.1).abs≤5 ∧ (K f.2.2).abs≤5)
    (hd : (H f.1-K f.1).abs≤d ∧ (H f.2.1-K f.2.1).abs≤d ∧ (H f.2.2-K f.2.2).abs≤d)
    (hu : n1 (sub2 (P f.2.1) (P f.1))≤B)
    (hv : n1 (sub2 (P f.2.2) (P f.1))≤B)
    (hi : (det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1)))⁻¹.abs≤B)
    (p : Q2) (hp : n1 p≤B) :
    n1 (sub2 (strain (gradient P H f) p) (strain (gradient P K f) p))≤320*B^5*d := by
  have hH : n1 (gradient P H f)≤40*B*B := by
    simpa only [show (8:Rat)*5=40 by decide +kernel] using gradient_bound P H f 5 B B hh hu hv hi
  have hK : n1 (gradient P K f)≤40*B*B := by
    simpa only [show (8:Rat)*5=40 by decide +kernel] using gradient_bound P K f 5 B B hk hu hv hi
  have hD := gradient_lip P H K f d B B hd hu hv hi
  have hs := strain_lip (gradient P H f) (gradient P K f) p
    (40*B*B) (8*d*B*B) B hH hK hD hp
  have he : (40*B*B)*B*(8*d*B*B)=320*B^5*d := by
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.mul_one]
    grind
  rw [he] at hs
  exact hs

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.strain_gradient_lip
