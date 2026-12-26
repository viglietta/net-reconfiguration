module

public import ConvexUnfolding.Nets.Canonical.PerturbAlgebra
public import ConvexUnfolding.Nets.Heights.Transition

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Uniform gradient and strain perturbation estimates

These estimates concern the literal rational gradient and cap strain.
Only corner heights, edge sizes and the inverse determinant are bounded.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.PropW

theorem n1_fst (p : Q2) : p.1.abs≤n1 p := by
  have := abs_nonneg' p.2
  unfold n1
  grind

theorem n1_snd (p : Q2) : p.2.abs≤n1 p := by
  have := abs_nonneg' p.1
  unfold n1
  grind

theorem gradient_bound (P : Nat → Q2) (H : Nat → Rat) (f : Nat × Nat × Nat) (M A D : Rat)
    (hh : (H f.1).abs≤M ∧ (H f.2.1).abs≤M ∧ (H f.2.2).abs≤M)
    (hu : n1 (sub2 (P f.2.1) (P f.1))≤A)
    (hv : n1 (sub2 (P f.2.2) (P f.1))≤A)
    (hi : (det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1)))⁻¹.abs≤D) :
    n1 (gradient P H f)≤8*M*A*D := by
  let u := sub2 (P f.2.1) (P f.1)
  let v := sub2 (P f.2.2) (P f.1)
  let x := H f.2.1-H f.1
  let y := H f.2.2-H f.1
  have hx : x.abs≤2*M := by
    have := abs_sub_le (H f.2.1) (H f.1)
    grind
  have hy : y.abs≤2*M := by
    have := abs_sub_le (H f.2.2) (H f.1)
    grind
  have hu1 : u.1.abs≤A := Rat.le_trans (n1_fst u) hu
  have hu2 : u.2.abs≤A := Rat.le_trans (n1_snd u) hu
  have hv1 : v.1.abs≤A := Rat.le_trans (n1_fst v) hv
  have hv2 : v.2.abs≤A := Rat.le_trans (n1_snd v) hv
  have hnx : (x*v.2-y*u.2).abs≤4*M*A := by
    have h1 := abs_mul_le_of x v.2 (2*M) A hx hv2
    have h2 := abs_mul_le_of y u.2 (2*M) A hy hu2
    have h3 := abs_sub_le (x*v.2) (y*u.2)
    grind
  have hny : (u.1*y-v.1*x).abs≤4*M*A := by
    have h1 := abs_mul_le_of u.1 y A (2*M) hu1 hy
    have h2 := abs_mul_le_of v.1 x A (2*M) hv1 hx
    have h3 := abs_sub_le (u.1*y) (v.1*x)
    grind
  have h1 := abs_mul_le_of (x*v.2-y*u.2) (det2 u v)⁻¹ (4*M*A) D hnx hi
  have h2 := abs_mul_le_of (u.1*y-v.1*x) (det2 u v)⁻¹ (4*M*A) D hny hi
  change ((x*v.2-y*u.2)/det2 u v).abs+((u.1*y-v.1*x)/det2 u v).abs≤_
  rw [Rat.div_def,Rat.div_def]
  grind

theorem gradient_sub (P : Nat → Q2) (H K : Nat → Rat) (f : Nat × Nat × Nat) :
    sub2 (gradient P H f) (gradient P K f)=gradient P (fun v => H v-K v) f := by
  apply Prod.ext <;> simp only [gradient,sub2,Rat.div_def] <;> grind

theorem gradient_lip (P : Nat → Q2) (H K : Nat → Rat) (f : Nat × Nat × Nat) (E A D : Rat)
    (hh : (H f.1-K f.1).abs≤E ∧ (H f.2.1-K f.2.1).abs≤E ∧ (H f.2.2-K f.2.2).abs≤E)
    (hu : n1 (sub2 (P f.2.1) (P f.1))≤A)
    (hv : n1 (sub2 (P f.2.2) (P f.1))≤A)
    (hi : (det2 (sub2 (P f.2.1) (P f.1)) (sub2 (P f.2.2) (P f.1)))⁻¹.abs≤D) :
    n1 (sub2 (gradient P H f) (gradient P K f))≤8*E*A*D := by
  rw [gradient_sub]
  exact gradient_bound P (fun v => H v-K v) f E A D hh hu hv hi

theorem strain_lip (g h p : Q2) (G E P : Rat)
    (hg : n1 g≤G) (hh : n1 h≤G) (he : n1 (sub2 g h)≤E) (hp : n1 p≤P) :
    n1 (sub2 (strain g p) (strain h p))≤G*P*E := by
  have hid : sub2 (strain g p) (strain h p)=
      scale2 (1/2) (add2 (scale2 (dot2 (sub2 g h) p) g)
        (scale2 (dot2 h p) (sub2 g h))) := by
    apply Prod.ext <;> simp only [strain,sub2,scale2,add2,dot2] <;> grind
  rw [hid]
  have hd1 := abs_pdot_le_of (sub2 g h) p E P he hp
  have hd2 := abs_pdot_le_of h p G P hh hp
  have h1 := n1_smul_le_of (dot2 (sub2 g h) p) g (E*P) G hd1 hg
  have h2 := n1_smul_le_of (dot2 h p) (sub2 g h) (G*P) E hd2 he
  change n1 (scale2 (dot2 (sub2 g h) p) g)≤E*P*G at h1
  change n1 (scale2 (dot2 h p) (sub2 g h))≤G*P*E at h2
  have hsum : n1 (add2 (scale2 (dot2 (sub2 g h) p) g)
      (scale2 (dot2 h p) (sub2 g h)))≤2*G*P*E := by
    have := n1_add2 (scale2 (dot2 (sub2 g h) p) g) (scale2 (dot2 h p) (sub2 g h))
    grind
  have hs := n1_smul_le_of (1/2)
    (add2 (scale2 (dot2 (sub2 g h) p) g) (scale2 (dot2 h p) (sub2 g h)))
    (1/2) (2*G*P*E) (by decide +kernel) hsum
  change n1 (scale2 (1/2) (add2 (scale2 (dot2 (sub2 g h) p) g)
    (scale2 (dot2 h p) (sub2 g h))))≤(1/2)*(2*G*P*E) at hs
  have hr : (1/2:Rat)*(2*G*P*E)=G*P*E := by grind
  rw [hr] at hs
  exact hs

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.gradient_lip
#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.strain_lip
