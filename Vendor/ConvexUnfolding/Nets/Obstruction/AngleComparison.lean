module

public import ConvexUnfolding.Nets.Obstruction.AngleAddition

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Magnitude-independent comparison and cancellation of angular sums
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.AngleComparison

open ConvexUnfolding.SectionI.Strong.FanOrder (up cr neg)
open AngleAddition (Angle Vec Before add prod)

def scale (k : Rat) (v : Vec) : Vec := (k*v.1,k*v.2)

def Same (a b : Angle) : Prop :=
  a.halves=b.halves ∧ ∃s : Rat, 0<s ∧ b.ray=scale s a.ray

theorem same_refl (a : Angle) : Same a a :=
  ⟨rfl,1,by decide,by unfold scale; apply Prod.ext <;> dsimp only <;> grind⟩

theorem same_symm (a b : Angle) (h : Same a b) : Same b a := by
  obtain ⟨he,k,hk,hv⟩ := h
  have hi := Rat.inv_mul_cancel k (show k≠0 by grind)
  refine ⟨he.symm,k⁻¹,Rat.inv_pos.mpr hk,?_⟩
  rw [hv]
  unfold scale
  apply Prod.ext <;> dsimp only <;> grind

theorem same_trans (a b c : Angle) (h : Same a b) (k : Same b c) : Same a c := by
  obtain ⟨he,t,ht,hv⟩ := h
  obtain ⟨ke,u,hu,kv⟩ := k
  refine ⟨he.trans ke,u*t,Rat.mul_pos hu ht,?_⟩
  rw [kv,hv]
  unfold scale
  apply Prod.ext <;> dsimp only <;> grind

private theorem up_scale (t : Rat) (ht : 0<t) (x : Vec) : up (scale t x) ↔ up x := by
  have n : t*x.2=0 ↔ x.2=0 := by rw [Rat.mul_eq_zero]; grind
  unfold scale up
  simp only [Rat.mul_pos_iff_of_pos_left ht,n]

private theorem prod_scale (k : Rat) (a b : Vec) : prod (scale k a) b=scale k (prod a b) := by
  unfold prod scale
  apply Prod.ext <;> dsimp only <;> grind

theorem same_add (a b c : Angle) (h : Same a b) : Same (add a c) (add b c) := by
  obtain ⟨he,t,ht,hv⟩ := h
  have hp : prod b.ray c.ray=scale t (prod a.ray c.ray) := by rw [hv,prod_scale]
  by_cases ha : up (prod a.ray c.ray)
  · have hb := (up_scale t ht _).mpr ha
    rw [←hp] at hb
    rw [AngleAddition.add_of_up _ _ ha,AngleAddition.add_of_up _ _ hb]
    exact ⟨by dsimp only; omega,t,ht,hp⟩
  · have hb : ¬up (prod b.ray c.ray) := by rw [hp,up_scale _ ht]; exact ha
    rw [AngleAddition.add_of_down _ _ ha,AngleAddition.add_of_down _ _ hb]
    refine ⟨by dsimp only; omega,t,ht,?_⟩
    change neg (prod b.ray c.ray)=scale t (neg (prod a.ray c.ray))
    rw [hp]
    unfold neg scale
    apply Prod.ext <;> dsimp only <;> grind

private theorem scaled_parallel (p q : Vec) (hp : up p) (hq : up q) (hc : cr p q=0) :
    ∃s : Rat, 0<s ∧ q=scale s p := by
  by_cases hy : p.2=0
  · have hx : 0<p.1 := by unfold up at hp; grind
    have qy : q.2=0 := by
      unfold cr at hc
      have hzero : p.1*q.2=0 := by grind
      exact (Rat.mul_eq_zero.mp hzero).resolve_left (by grind)
    have qx : 0<q.1 := by unfold up at hq; grind
    have hi := Rat.inv_mul_cancel p.1 (show p.1≠0 by grind)
    refine ⟨q.1*p.1⁻¹,Rat.mul_pos qx (Rat.inv_pos.mpr hx),?_⟩
    unfold scale
    apply Prod.ext <;> dsimp only <;> grind
  · have py : 0<p.2 := by unfold up at hp; grind
    have qy : 0<q.2 := by
      unfold cr at hc
      rcases hq with h|⟨h0,hx⟩
      · exact h
      · have := Rat.mul_pos py hx
        grind
    have hi := Rat.inv_mul_cancel p.2 hy
    unfold cr at hc
    have he := congrArg (fun t => t*p.2⁻¹) hc
    refine ⟨q.2*p.2⁻¹,Rat.mul_pos qy (Rat.inv_pos.mpr py),?_⟩
    unfold scale
    apply Prod.ext <;> dsimp only <;> grind

theorem trichotomy (a b : Angle) : Before a b ∨ Same a b ∨ Before b a := by
  by_cases h : a.halves<b.halves
  · exact Or.inl (Or.inl h)
  by_cases k : b.halves<a.halves
  · exact Or.inr (Or.inr (Or.inl k))
  have eq : a.halves=b.halves := by omega
  by_cases v : 0<cr a.ray b.ray
  · exact Or.inl (Or.inr ⟨eq,v⟩)
  by_cases z : cr a.ray b.ray=0
  · exact Or.inr (Or.inl ⟨eq,scaled_parallel _ _ a.upper b.upper z⟩)
  · have e : cr b.ray a.ray= -cr a.ray b.ray := by unfold cr; grind
    exact Or.inr (Or.inr (Or.inr ⟨eq.symm,by grind⟩))

theorem same_not_before (a b : Angle) (h : Same a b) : ¬Before a b := by
  obtain ⟨he,t,_,hv⟩ := h
  intro hb
  rcases hb with hn|⟨_,hr⟩
  · omega
  · rw [hv] at hr
    unfold cr scale at hr
    grind

theorem before_add_iff (a b c : Angle) : Before (add a c) (add b c) ↔ Before a b := by
  refine ⟨?_,AngleAddition.before_add a b c⟩
  intro h
  rcases trichotomy a b with h'|h'|h'
  · exact h'
  · exact False.elim (same_not_before _ _ (same_add _ _ _ h') h)
  · have cycle := AngleAddition.before_trans _ _ _ h (AngleAddition.before_add _ _ c h')
    exact False.elim (same_not_before _ _ (same_refl _) cycle)

def halves (n : Nat) : Angle := ⟨n,(1,0),Or.inr ⟨rfl,by decide⟩⟩

theorem same_halves (a : Angle) {n : Nat} (h : a.halves=n) (hz : a.ray.2=0) : Same (halves n) a := by
  have up0 := a.upper
  have hx : 0<a.ray.1 := by unfold up at up0; grind
  refine ⟨h.symm,a.ray.1,hx,?_⟩
  change a.ray=(a.ray.1*1,a.ray.1*0)
  apply Prod.ext <;> dsimp only <;> grind

end ConvexUnfolding.SectionJ.AngleComparison

#print axioms ConvexUnfolding.SectionJ.AngleComparison.before_add_iff
