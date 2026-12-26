module

public import ConvexUnfolding.Nets.Heights.Quadratic
public import ConvexUnfolding.Nets.Tables.H1AffineCurvature

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Five-parameter separate quadratics for the actual nominal pipeline

SeparateQuad permits exactly the constant, five linear terms and five squares.
It contains no mixed products. A face gradient affine in a single parameter
therefore has a separate-quadratic strain. The result is generic algebra; it
does not assume any recorded row coefficient equals an actual row.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT

def SeparateQuad (F : (Nat → Rat) → Rat) : Prop :=
  ∃ c : Rat, ∃ b q : Nat → Rat, ∀ t,
    F t=c+psum 5 (fun j => b j*t j+q j*t j*t j)

def SeparateQuad2 (F : (Nat → Rat) → Q2) : Prop :=
  SeparateQuad (fun t => (F t).1) ∧ SeparateQuad (fun t => (F t).2)

def SeparateQuadF (F : (Nat → Rat) → Rat × Q2) : Prop :=
  SeparateQuad (fun t => (F t).1) ∧ SeparateQuad2 (fun t => (F t).2)

theorem separateQuad_const (c : Rat) : SeparateQuad (fun _ => c) :=
  ⟨c,fun _ => 0,fun _ => 0,fun _ => by rw [psum_zero' 5 _ (fun _ _ => by grind)]; grind⟩

theorem separateQuad_congr {F G : (Nat → Rat) → Rat} (hF : SeparateQuad F)
    (h : ∀ t, G t=F t) : SeparateQuad G := by
  rw [show G=F from funext h]
  exact hF

theorem separateQuad_add {F G : (Nat → Rat) → Rat} (hF : SeparateQuad F) (hG : SeparateQuad G) :
    SeparateQuad (fun t => F t+G t) := by
  obtain ⟨c,b,q,h⟩ := hF
  obtain ⟨c',b',q',h'⟩ := hG
  refine ⟨c+c',fun j => b j+b' j,fun j => q j+q' j,fun t => ?_⟩
  simp only []
  rw [h,h',psum_add' 5 (fun j => b j*t j+q j*t j*t j)
    (fun j => b' j*t j+q' j*t j*t j)
    (fun j => (b j+b' j)*t j+(q j+q' j)*t j*t j) (fun _ => by grind)]
  grind

theorem separateQuad_scale (a : Rat) {F : (Nat → Rat) → Rat} (hF : SeparateQuad F) :
    SeparateQuad (fun t => a*F t) := by
  obtain ⟨c,b,q,h⟩ := hF
  refine ⟨a*c,fun j => a*b j,fun j => a*q j,fun t => ?_⟩
  simp only []
  rw [h,psum_smul' 5 a (fun j => b j*t j+q j*t j*t j)
    (fun j => a*b j*t j+a*q j*t j*t j) (fun _ => by grind)]
  grind

theorem separateQuad_sub {F G : (Nat → Rat) → Rat} (hF : SeparateQuad F) (hG : SeparateQuad G) :
    SeparateQuad (fun t => F t-G t) :=
  separateQuad_congr (separateQuad_add hF (separateQuad_scale (-1) hG)) (fun _ => by grind)

theorem separateQuad_mulc {F : (Nat → Rat) → Rat} (hF : SeparateQuad F) (a : Rat) :
    SeparateQuad (fun t => F t*a) :=
  separateQuad_congr (separateQuad_scale a hF) (fun _ => Rat.mul_comm _ _)

theorem separateQuad_div {F : (Nat → Rat) → Rat} (hF : SeparateQuad F) (a : Rat) :
    SeparateQuad (fun t => F t/a) := by
  exact separateQuad_congr (separateQuad_mulc hF a⁻¹) (fun _ => Rat.div_def _ _)

theorem separateQuad_single (c b q : Rat) (j : Nat) (hj : j<5) :
    SeparateQuad (fun t => c+b*t j+q*t j*t j) := by
  refine ⟨c,fun k => if k=j then b else 0,fun k => if k=j then q else 0,fun t => ?_⟩
  rw [psum_eq_single 5 j _ hj (fun k _ hk => by simp only [hk,ite_false]; grind)]
  simp only [ite_true]
  grind

theorem separateQuad2_const (v : Q2) : SeparateQuad2 (fun _ => v) :=
  ⟨separateQuad_const _,separateQuad_const _⟩

theorem separateQuadF_const (v : Rat × Q2) : SeparateQuadF (fun _ => v) :=
  ⟨separateQuad_const _,separateQuad2_const _⟩

theorem separateQuad2_add {F G : (Nat → Rat) → Q2} (hF : SeparateQuad2 F) (hG : SeparateQuad2 G) :
    SeparateQuad2 (fun t => add2 (F t) (G t)) :=
  ⟨separateQuad_add hF.1 hG.1,separateQuad_add hF.2 hG.2⟩

theorem separateQuad2_sub {F G : (Nat → Rat) → Q2} (hF : SeparateQuad2 F) (hG : SeparateQuad2 G) :
    SeparateQuad2 (fun t => sub2 (F t) (G t)) :=
  ⟨separateQuad_sub hF.1 hG.1,separateQuad_sub hF.2 hG.2⟩

theorem separateQuad2_scale {F : (Nat → Rat) → Rat} (hF : SeparateQuad F) (v : Q2) :
    SeparateQuad2 (fun t => scale2 (F t) v) :=
  ⟨separateQuad_mulc hF _,separateQuad_mulc hF _⟩

theorem separateQuad_dot {F : (Nat → Rat) → Q2} (hF : SeparateQuad2 F) (v : Q2) :
    SeparateQuad (fun t => dot2 (F t) v) :=
  separateQuad_add (separateQuad_mulc hF.1 _) (separateQuad_mulc hF.2 _)

theorem separateQuad_det (v : Q2) {F : (Nat → Rat) → Q2} (hF : SeparateQuad2 F) :
    SeparateQuad (fun t => det2 v (F t)) :=
  separateQuad_sub (separateQuad_scale v.1 hF.2) (separateQuad_scale v.2 hF.1)

/-- A gradient affine in one parameter produces no mixed-parameter strain. -/
theorem strain_separateQuad (g0 g1 p : Q2) (j : Nat) (hj : j<5) :
    SeparateQuad2 (fun t => strain (add2 g0 (scale2 (t j) g1)) p) := by
  constructor
  · apply separateQuad_congr
      (separateQuad_single (dot2 g0 p*g0.1/2)
        ((dot2 g0 p*g1.1+dot2 g1 p*g0.1)/2) (dot2 g1 p*g1.1/2) j hj)
    intro t
    simp only [strain,add2,scale2,dot2]
    grind
  · apply separateQuad_congr
      (separateQuad_single (dot2 g0 p*g0.2/2)
        ((dot2 g0 p*g1.2+dot2 g1 p*g0.2)/2) (dot2 g1 p*g1.2/2) j hj)
    intro t
    simp only [strain,add2,scale2,dot2]
    grind

/-- Affine dependence of the literal gradient on the heights. -/
theorem gradient_affine (P : Nat → Q2) (H D : Nat → Rat) (t : Rat) (f : Nat × Nat × Nat) :
    gradient P (fun v => H v+t*D v) f=add2 (gradient P H f) (scale2 t (gradient P D f)) := by
  unfold gradient
  generalize sub2 (P f.2.1) (P f.1)=u
  generalize sub2 (P f.2.2) (P f.1)=v
  apply Prod.ext <;> simp only [add2,scale2,Rat.div_def] <;> grind

theorem capS_separateQuad (P : Nat → Q2) (N : Nat) (L : LayoutState)
    (H : (Nat → Rat) → Nat → Rat)
    (hg : ∀ q, ∃ j, j<5 ∧ ∃ g0 g1 : Q2, ∀ t,
      capG P (H t) N L q=add2 g0 (scale2 (t j) g1)) (q : Nat) (p : Q2) :
    SeparateQuad2 (fun t => capS P (H t) N L q p) := by
  obtain ⟨j,hj,g0,g1,he⟩ := hg q
  have eq : (fun t => capS P (H t) N L q p)=(fun t => strain (add2 g0 (scale2 (t j) g1)) p) := by
    funext t
    change strain (capG P (H t) N L q) p=_
    rw [he]
  rw [eq]
  exact strain_separateQuad g0 g1 p j hj

theorem fieldAt_separateQuad (P : Nat → Q2) (N : Nat) (L : LayoutState)
    (H : (Nat → Rat) → Nat → Rat) (hc : ∀ q p, SeparateQuad2 (fun t => capS P (H t) N L q p))
    (q : Nat) (ff : (Nat → Rat) → Rat × Q2) (hf : SeparateQuadF ff) (p : Q2) :
    SeparateQuad2 (fun t => fieldAt P (H t) N L q (ff t) p) :=
  separateQuad2_add (hc q p) (separateQuad2_add hf.2 (separateQuad2_scale hf.1 _))

theorem newField_separateQuad (uf : (Nat → Rat) → Q2 → Q2)
    (cs : (Nat → Rat) → Nat → Q2 → Q2) (lp : Nat → Q2) (gab : Nat × Nat × Nat)
    (hu : ∀ p, SeparateQuad2 (fun t => uf t p)) (hc : ∀ q p, SeparateQuad2 (fun t => cs t q p)) :
    SeparateQuadF (fun t => newField (uf t) (cs t) lp gab) := by
  have hw := separateQuad2_sub (separateQuad2_sub (hu (lp gab.2.2)) (hu (lp gab.2.1)))
    (hc gab.1 (sub2 (lp gab.2.2) (lp gab.2.1)))
  have ho := separateQuad_div (separateQuad_dot hw (J2 (sub2 (lp gab.2.2) (lp gab.2.1))))
    (dot2 (sub2 (lp gab.2.2) (lp gab.2.1)) (sub2 (lp gab.2.2) (lp gab.2.1)))
  exact ⟨ho,separateQuad2_sub (separateQuad2_sub (hu _) (hc _ _)) (separateQuad2_scale ho _)⟩

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.strain_separateQuad
#print axioms ConvexUnfolding.SectionJ.Registered.gradient_affine
#print axioms ConvexUnfolding.SectionJ.Registered.newField_separateQuad
