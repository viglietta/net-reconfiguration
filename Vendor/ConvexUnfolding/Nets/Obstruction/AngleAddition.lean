module

public import ConvexUnfolding.Nets.Strong.FanOrder

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact addition of rational directions without discarding full turns

A natural number counts completed half turns. The residual direction in
the upper half plane can carry an arbitrary positive length, so products
and determinants stay rational.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.AngleAddition

open ConvexUnfolding.SectionI.Strong.FanOrder (up cr NZ neg norm_pos up_neg up_nonneg up_trans up_split)

abbrev Vec := Rat × Rat

def prod (a b : Vec) : Vec := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

private theorem comm (a b : Vec) : prod a b=prod b a := by
  apply Prod.ext <;> unfold prod <;> grind

private theorem assoc (a b c : Vec) : prod (prod a b) c=prod a (prod b c) := by
  apply Prod.ext <;> unfold prod <;> grind

private theorem neg_left (a b : Vec) : prod (neg a) b=neg (prod a b) := by
  apply Prod.ext <;> unfold neg prod <;> grind

private theorem neg_right (a b : Vec) : prod a (neg b)=neg (prod a b) := by
  rw [comm,neg_left,comm b a]

private theorem neg_neg (a : Vec) : neg (neg a)=a := by apply Prod.ext <;> unfold neg <;> grind

theorem up_nz (a : Vec) (h : up a) : NZ a := by unfold up NZ at *; grind

theorem prod_nz (a b : Vec) (ha : NZ a) (hb : NZ b) : NZ (prod a b) := by
  have hp := Rat.mul_pos (norm_pos a ha) (norm_pos b hb)
  unfold NZ prod
  apply Classical.byContradiction
  intro hn
  have e1 : a.1*b.1-a.2*b.2=0 := by grind
  have e2 : a.1*b.2+a.2*b.1=0 := by grind
  have eqn : (a.1*a.1+a.2*a.2)*(b.1*b.1+b.2*b.2) =
      (a.1*b.1-a.2*b.2)*(a.1*b.1-a.2*b.2)+(a.1*b.2+a.2*b.1)*(a.1*b.2+a.2*b.1) := by grind
  rw [eqn,e1,e2] at hp
  grind

theorem neg_up (a : Vec) (ha : NZ a) : up (neg a) ↔ ¬up a := by
  constructor
  · intro h h'
    unfold neg up at *
    grind
  · exact up_neg a ha

private theorem product_upper (x z : Vec) (hx : up x) (hz : 0<z.2) :
    up (prod x z) ↔ 0<cr x (-z.1,z.2) := by
  change (0<x.1*z.2+x.2*z.1 ∨ (x.1*z.2+x.2*z.1=0 ∧ 0<x.1*z.1-x.2*z.2)) ↔
    0<x.1*z.2-x.2*(-z.1)
  constructor
  · rintro (h|⟨h,h'⟩)
    · grind
    · have hnon := up_nonneg x hx
      have hp := Rat.mul_pos hz h'
      have he : z.2*(x.1*z.1-x.2*z.2) = -x.2*(z.1*z.1+z.2*z.2) := by
        have := congrArg (fun v => v*z.1) h
        grind
      have hn := norm_pos z (Or.inr (by grind))
      have := Rat.mul_nonneg hnon (Rat.le_of_lt hn)
      grind
  · intro h; left; grind

theorem product_positive_y (p q : Vec) (hp : up p) (hq : 0<q.2) (h : up (prod p q)) : 0<(prod p q).2 := by
  have h' := (product_upper p q hp hq).mp h
  unfold cr at h'
  unfold prod
  grind

private theorem horizontal (a b : Vec) (ha : up a) (h0 : a.2=0) :
    up (prod a b) ↔ up b := by
  have hp : 0<a.1 := by unfold up at ha; grind
  change (0<a.1*b.2+a.2*b.1 ∨ (a.1*b.2+a.2*b.1=0 ∧ 0<a.1*b.1-a.2*b.2)) ↔ _
  unfold up
  have hb := Rat.mul_pos_iff_of_pos_left (b:=b.2) hp
  have hx := Rat.mul_pos_iff_of_pos_left (b:=b.1) hp
  have hz : a.1*b.2=0 ↔ b.2=0 := by rw [Rat.mul_eq_zero]; grind
  rw [h0]
  grind

private theorem subarc (a b c : Vec) (ha : up a) (hb : up b) (hc : up c)
    (hab : up (prod a b)) (habc : up (prod (prod a b) c)) : up (prod b c) := by
  by_cases h0 : a.2=0
  · apply (horizontal a (prod b c) ha h0).mp
    rwa [←assoc]
  by_cases h1 : c.2=0
  · rw [comm]
    exact (horizontal c b hc h1).mpr hb
  have hy : 0<a.2 := by unfold up at ha; grind
  have hcy : 0<c.2 := by unfold up at hc; grind
  have hba : 0<cr b (prod a b) := by
    have e : cr b (prod a b)=a.2*(b.1*b.1+b.2*b.2) := by unfold cr prod; grind
    rw [e]
    exact Rat.mul_pos hy (norm_pos b (up_nz b hb))
  exact (product_upper b c hb hcy).mpr
    (up_trans b (prod a b) (-c.1,c.2) hb hab (Or.inl hcy) hba ((product_upper _ _ hab hcy).mp habc))

structure Angle where
  halves : Nat
  ray : Vec
  upper : up ray

noncomputable def add (a b : Angle) : Angle := by
  classical
  let v := prod a.ray b.ray
  exact if h : up v then ⟨a.halves+b.halves,v,h⟩ else
    ⟨a.halves+b.halves+1,neg v,(neg_up v (prod_nz _ _ (up_nz _ a.upper) (up_nz _ b.upper))).mpr h⟩

theorem add_of_up (a b : Angle) (h : up (prod a.ray b.ray)) :
    add a b=⟨a.halves+b.halves,prod a.ray b.ray,h⟩ := by
  classical
  exact dite_eq_left h

theorem add_of_down (a b : Angle) (h : ¬up (prod a.ray b.ray)) :
    add a b=⟨a.halves+b.halves+1,neg (prod a.ray b.ray),
      (neg_up _ (prod_nz _ _ (up_nz _ a.upper) (up_nz _ b.upper))).mpr h⟩ := by
  classical
  exact dite_eq_right h

theorem add_comm (a b : Angle) : add a b=add b a := by
  classical
  unfold add
  simp only [comm b.ray a.ray,Nat.add_comm b.halves a.halves]

theorem add_assoc (a b c : Angle) : add (add a b) c=add a (add b c) := by
  classical
  have e := assoc a.ray b.ray c.ray
  let v := prod (prod a.ray b.ray) c.ray
  have hv : NZ v := prod_nz _ _ (prod_nz _ _ (up_nz _ a.upper) (up_nz _ b.upper)) (up_nz _ c.upper)
  have ni := neg_up v hv
  have same : prod a.ray (prod b.ray c.ray)=v := e.symm
  have n1 : prod (neg (prod a.ray b.ray)) c.ray=neg v := neg_left _ _
  have n2 : prod a.ray (neg (prod b.ray c.ray))=neg v := (neg_right _ _).trans (congrArg neg same)
  have alt : prod (prod c.ray b.ray) a.ray=v := by rw [comm c.ray b.ray,comm _ a.ray,same]
  by_cases h1 : up (prod a.ray b.ray) <;> by_cases h2 : up (prod b.ray c.ray) <;> by_cases h3 : up v
  all_goals try
    have := subarc a.ray b.ray c.ray a.upper b.upper c.upper h1 h3
    contradiction
  all_goals try
    have h2' : up (prod c.ray b.ray) := by rwa [comm]
    have := subarc c.ray b.ray a.ray c.upper b.upper a.upper h2' (alt ▸ h3)
    rw [comm b.ray a.ray] at this
    contradiction
  all_goals
    have wh : up (prod (prod a.ray b.ray) c.ray) ↔ up v := Iff.rfl
    simp only [add,h1,h2,dif_pos,dif_neg,wh,same,n1,n2,ni,h3,not_true_eq_false,not_false_eq_true,
      neg_neg,Nat.add_assoc,Nat.add_comm 1 c.halves] <;> rfl


/-- Compare lifted angular positions, ignoring positive radial rescaling. -/
def Before (a b : Angle) : Prop :=
  a.halves<b.halves ∨ (a.halves=b.halves ∧ 0<cr a.ray b.ray)

theorem before_trans (a b c : Angle) (h : Before a b) (k : Before b c) : Before a c := by
  rcases h with h|⟨he,h⟩ <;> rcases k with k|⟨ke,k⟩
  · exact Or.inl (Nat.lt_trans h k)
  · exact Or.inl (ke ▸ h)
  · exact Or.inl (he ▸ k)
  · exact Or.inr ⟨he.trans ke,up_trans _ _ _ a.upper b.upper c.upper h k⟩

private theorem threshold (a b c : Angle) (ha : ¬up (prod a.ray c.ray))
    (hb : up (prod b.ray c.ray)) : 0<cr b.ray a.ray := by
  by_cases h0 : c.ray.2=0
  · have hh : up (prod c.ray a.ray) := (horizontal _ _ c.upper h0).mpr a.upper
    rw [comm] at hh
    contradiction
  have hp := up_nonneg _ c.upper
  have hpos : 0<c.ray.2 := by grind
  have hb' := (product_upper _ _ b.upper hpos).mp hb
  rcases up_split b.ray a.ray (-c.ray.1,c.ray.2) b.upper a.upper (Or.inl hpos) hb' with h|h
  · exact h
  · exact False.elim (ha ((product_upper _ _ a.upper hpos).mpr h))

private theorem cr_prod (a b z : Vec) :
    cr (prod a z) (prod b z)=(z.1*z.1+z.2*z.2)*cr a b := by unfold cr prod; grind

private theorem neg_cr (a b : Vec) : cr (neg a) b = -cr a b := by unfold cr neg; grind
private theorem cr_neg (a b : Vec) : cr a (neg b) = -cr a b := by unfold cr neg; grind

/-- Strict angular comparisons are preserved when a common angle is
added, including when just one representative changes half planes. -/
theorem before_add (a b c : Angle) (h : Before a b) : Before (add a c) (add b c) := by
  classical
  have norm := norm_pos c.ray (up_nz _ c.upper)
  have skew : cr b.ray a.ray = -cr a.ray b.ray := by unfold cr; grind
  by_cases ha : up (prod a.ray c.ray) <;> by_cases hb : up (prod b.ray c.ray)
  · rw [add_of_up _ _ ha,add_of_up _ _ hb]
    simp only [Before,cr_prod]
    rcases h with h|⟨he,h⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega,Rat.mul_pos norm h⟩
  · rw [add_of_up _ _ ha,add_of_down _ _ hb]
    simp only [Before]
    rcases h with h|⟨he,h⟩ <;> exact Or.inl (by omega)
  · have hh := threshold a b c ha hb
    have hp := Rat.mul_pos norm hh
    rw [skew] at hp
    rw [add_of_down _ _ ha,add_of_up _ _ hb]
    simp only [Before,neg_cr,cr_prod]
    rcases h with h|⟨he,h⟩
    · by_cases gap : a.halves+1<b.halves
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega,by grind⟩
    · exfalso
      grind
  · rw [add_of_down _ _ ha,add_of_down _ _ hb]
    simp only [Before,neg_cr,cr_neg,cr_prod]
    rcases h with h|⟨he,h⟩
    · exact Or.inl (by omega)
    · have hp := Rat.mul_pos norm h
      exact Or.inr ⟨by omega,by grind⟩

end ConvexUnfolding.SectionJ.AngleAddition

#print axioms ConvexUnfolding.SectionJ.AngleAddition.add_assoc

#print axioms ConvexUnfolding.SectionJ.AngleAddition.before_add
