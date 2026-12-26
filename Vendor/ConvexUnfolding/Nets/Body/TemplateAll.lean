module

public import ConvexUnfolding.Nets.Body.FixedInduction
public import ConvexUnfolding.Nets.Body.RegisterBounds
public import ConvexUnfolding.Polyhedron.Source.SourceCoefficientHeights

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Template bounds for every subexpression (registers)

Module `ConvexUnfolding.Nets.Body.TemplateAll`, namespace
`ConvexUnfolding.SectionI.Con`.

* `UBP U e`: `annotate e = some a` with `UB a U`. **`lin_sound_all`**: if every subexpression of every
  hole is `UBP U` and `InvOK h R t`, every subexpression of `t.fill h` is `UBP (linVal t.lin U R + U)`.
* `HP u B e`: the value at `u`, the jet value and the jet slope of `e` have `Height B`
  (`RationalHeight.Height`: numerator and denominator `≤ 2^B`). `Tmpl.jlin` (hole, parameter, constant
  coefficients). **`jlin_sound`**: if every subexpression of every hole is `HP u B` and `Height W u`, then
  `t.fill h` is `HP u (linVal t.jlin B W)` and every subexpression is `HP u (linVal t.jlin B W + B)`.
* `height_of_ratBits`, `ratBits_of_height`: `ratBits q ≤ B → Height B q → ratBits q ≤ B + 1`.

No statement about the actual construction.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.AnalyticCircuit
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionC.PointwiseEvaluation (value)

/-! ## Heights and bits -/

theorem bl_le_of_lt (n m : Nat) (h : n<2^m) : bitLength n≤m := by
  unfold bitLength
  by_cases h0 : n=0
  · simp [h0]
  · simp only [h0,↓reduceIte]
    have := (Nat.log2_lt h0).mpr h
    omega

theorem height_of_ratBits (q : Rat) (B : Nat) (h : ratBits q≤B) : Height B q := by
  unfold ratBits at h
  have h1 : bitLength q.num.natAbs≤B := Nat.le_trans (Nat.le_max_left _ _) h
  have h2 : bitLength q.den≤B := Nat.le_trans (Nat.le_max_right _ _) h
  exact ⟨Nat.le_trans (bitLength_upper _) (Nat.pow_le_pow_right (by decide) h1),
    Nat.le_trans (bitLength_upper _) (Nat.pow_le_pow_right (by decide) h2)⟩

theorem height_ratBits (q : Rat) : Height (ratBits q) q := height_of_ratBits q _ (Nat.le_refl _)

theorem ratBits_of_height (q : Rat) (B : Nat) (h : Height B q) : ratBits q≤B+1 := by
  have hp : 2^B<2^(B+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact Nat.max_le.mpr ⟨bl_le_of_lt _ _ (by have := h.1; omega),bl_le_of_lt _ _ (by have := h.2; omega)⟩

/-! ## Subexpressions -/

theorem allSub_top {P : Expr → Prop} : ∀ e, Expr.AllSub P e → P e
  | .const _, h => h
  | .param, h => h
  | .neg _, h => h.1
  | .add _ _, h => h.1
  | .mul _ _, h => h.1
  | .inv _, h => h.1

/-! ## Annotation bounds for every subexpression -/

def UBP (U : Nat) (e : Expr) : Prop := ∃ a, annotate e=some a ∧ UB a U

theorem ubp_mono {U V : Nat} (hUV : U≤V) : ∀ e, UBP U e → UBP V e :=
  fun _ ⟨a,ha,hb⟩ => ⟨a,ha,ub_mono hb hUV⟩

theorem linVal_add (a b : Tmpl) (U R : Nat) :
    linVal (Tmpl.add a b).lin U R=linVal a.lin U R+linVal b.lin U R+1 := by
  simp only [linVal,Tmpl.lin,Nat.add_mul]; omega

theorem linVal_mul (a b : Tmpl) (U R : Nat) :
    linVal (Tmpl.mul a b).lin U R=linVal a.lin U R+linVal b.lin U R+3 := by
  simp only [linVal,Tmpl.lin,Nat.add_mul]; omega

theorem linVal_inv (a : Tmpl) (k c U R : Nat) :
    linVal a.lin U R≤linVal (Tmpl.inv a k c).lin U R := by
  simp only [linVal,Tmpl.lin,Nat.add_mul,Nat.mul_assoc]; omega

/-- **Annotation bounds for every subexpression of a filled template.** -/
theorem lin_sound_all (h : Nat → Expr) (U R : Nat) (hh : ∀ i, Expr.AllSub (UBP U) (h i)) :
    ∀ t : Tmpl, InvOK h R t → Expr.AllSub (UBP (linVal t.lin U R+U)) (t.fill h) := by
  have htop : ∀ i, ∃ a, annotate (h i)=some a ∧ UB a U := fun i => allSub_top _ (hh i)
  have top : ∀ t : Tmpl, InvOK h R t → UBP (linVal t.lin U R+U) (t.fill h) := fun t hi =>
    ubp_mono (by omega) _ (lin_sound h U R htop t hi)
  intro t
  induction t with
  | const q => exact fun hi => top _ hi
  | param => exact fun hi => top _ hi
  | hole i => exact fun _ => allSub_mono (ubp_mono (by simp [linVal,Tmpl.lin])) _ (hh i)
  | neg a ih => exact fun hi => ⟨top _ hi,ih hi⟩
  | add a b iha ihb =>
    intro hi
    refine ⟨top _ hi,allSub_mono (ubp_mono ?_) _ (iha hi.1),allSub_mono (ubp_mono ?_) _ (ihb hi.2)⟩ <;>
      rw [linVal_add] <;> omega
  | mul a b iha ihb =>
    intro hi
    refine ⟨top _ hi,allSub_mono (ubp_mono ?_) _ (iha hi.1),allSub_mono (ubp_mono ?_) _ (ihb hi.2)⟩ <;>
      rw [linVal_mul] <;> omega
  | inv a k c ih =>
    intro hi
    exact ⟨top _ hi,allSub_mono (ubp_mono (by have := linVal_inv a k c U R; omega)) _ (ih hi.1)⟩

/-! ## Heights for every subexpression -/

/-- Value at `u`, jet value and jet slope have height `B`. -/
def HP (u : Rat) (B : Nat) (e : Expr) : Prop :=
  Height B (value u e) ∧ Height B (totalJet e).value ∧ Height B (totalJet e).slope

theorem hp_mono {u : Rat} {B C : Nat} (hBC : B≤C) : ∀ e, HP u B e → HP u C e :=
  fun _ h => ⟨height_mono h.1 hBC,height_mono h.2.1 hBC,height_mono h.2.2 hBC⟩

/-- Height coefficients of a template: hole, parameter, constant. -/
def Tmpl.jlin : Tmpl → Nat × Nat × Nat
  | .const q => (0,0,ratBits q)
  | .param => (0,1,0)
  | .hole _ => (1,0,0)
  | .neg a => a.jlin
  | .add a b => (a.jlin.1+b.jlin.1,a.jlin.2.1+b.jlin.2.1,a.jlin.2.2+b.jlin.2.2+1)
  | .mul a b => (2*(a.jlin.1+b.jlin.1),2*(a.jlin.2.1+b.jlin.2.1),2*(a.jlin.2.2+b.jlin.2.2)+1)
  | .inv a _ _ => (3*a.jlin.1,3*a.jlin.2.1,3*a.jlin.2.2)

theorem jlinVal_add (a b : Tmpl) (B W : Nat) :
    linVal (Tmpl.add a b).jlin B W=linVal a.jlin B W+linVal b.jlin B W+1 := by
  simp only [linVal,Tmpl.jlin,Nat.add_mul]; omega

theorem jlinVal_mul (a b : Tmpl) (B W : Nat) :
    linVal (Tmpl.mul a b).jlin B W=2*(linVal a.jlin B W+linVal b.jlin B W)+1 := by
  simp only [linVal,Tmpl.jlin,Nat.add_mul,Nat.mul_assoc]; omega

theorem jlinVal_inv (a : Tmpl) (k c B W : Nat) :
    linVal (Tmpl.inv a k c).jlin B W=3*linVal a.jlin B W := by
  simp only [linVal,Tmpl.jlin,Nat.mul_assoc]; omega

theorem hp_const (u q : Rat) : HP u (ratBits q) (.const q) :=
  ⟨height_ratBits q,height_ratBits q,height_mono height_zero (Nat.zero_le _)⟩

theorem hp_param (u : Rat) (W : Nat) (hu : Height W u) : HP u W .param :=
  ⟨hu,height_mono height_zero (Nat.zero_le _),height_mono height_one (Nat.zero_le _)⟩

theorem hp_neg (u : Rat) (X : Nat) (e : Expr) (h : HP u X e) : HP u X (.neg e) :=
  ⟨height_neg h.1,height_neg h.2.1,height_neg h.2.2⟩

theorem hp_add (u : Rat) (X Y : Nat) (e f : Expr) (he : HP u X e) (hf : HP u Y f) :
    HP u (X+Y+1) (.add e f) :=
  ⟨height_add he.1 hf.1,height_add he.2.1 hf.2.1,height_add he.2.2 hf.2.2⟩

theorem hp_mul (u : Rat) (X Y : Nat) (e f : Expr) (he : HP u X e) (hf : HP u Y f) :
    HP u (2*(X+Y)+1) (.mul e f) := by
  refine ⟨height_mono (height_mul he.1 hf.1) (by omega),height_mono (height_mul he.2.1 hf.2.1) (by omega),?_⟩
  show Height _ ((totalJet e).slope*(totalJet f).value+(totalJet e).value*(totalJet f).slope)
  exact height_mono (height_add (height_mul he.2.2 hf.2.1) (height_mul he.2.1 hf.2.2)) (by omega)

theorem hp_inv (u : Rat) (X : Nat) (e : Expr) (h : HP u X e) : HP u (3*X) (.inv e) := by
  refine ⟨?_,?_,?_⟩
  · show Height _ (1/value u e)
    exact height_mono (height_div height_one h.1) (by omega)
  · show Height _ (1/(totalJet e).value)
    exact height_mono (height_div height_one h.2.1) (by omega)
  · show Height _ (-(totalJet e).slope/((totalJet e).value*(totalJet e).value))
    exact height_mono (height_div (height_neg h.2.2) (height_mul h.2.1 h.2.1)) (by omega)

/-- **Height bounds for every subexpression of a filled template.** -/
theorem jlin_sound (h : Nat → Expr) (u : Rat) (B W : Nat) (hu : Height W u)
    (hh : ∀ i, Expr.AllSub (HP u B) (h i)) : ∀ t : Tmpl,
      HP u (linVal t.jlin B W) (t.fill h) ∧ Expr.AllSub (HP u (linVal t.jlin B W+B)) (t.fill h) := by
  intro t
  induction t with
  | const q =>
    have h1 : HP u (linVal (Tmpl.const q).jlin B W) (.const q) := by
      simpa [linVal,Tmpl.jlin] using hp_const u q
    exact ⟨h1,hp_mono (by omega) _ h1⟩
  | param =>
    have h1 : HP u (linVal Tmpl.param.jlin B W) .param := by
      simpa [linVal,Tmpl.jlin] using hp_param u W hu
    exact ⟨h1,hp_mono (by omega) _ h1⟩
  | hole i =>
    have e : linVal (Tmpl.hole i).jlin B W=B := by simp [linVal,Tmpl.jlin]
    rw [e]
    exact ⟨allSub_top _ (hh i),allSub_mono (hp_mono (by omega)) _ (hh i)⟩
  | neg a ih =>
    have e : linVal (Tmpl.neg a).jlin B W=linVal a.jlin B W := rfl
    rw [e]
    have h1 := hp_neg u _ _ ih.1
    exact ⟨h1,hp_mono (by omega) _ h1,ih.2⟩
  | add a b iha ihb =>
    have h1 := hp_add u _ _ _ _ iha.1 ihb.1
    rw [←jlinVal_add] at h1
    refine ⟨h1,hp_mono (by omega) _ h1,allSub_mono (hp_mono ?_) _ iha.2,allSub_mono (hp_mono ?_) _ ihb.2⟩ <;>
      rw [jlinVal_add] <;> omega
  | mul a b iha ihb =>
    have h1 := hp_mul u _ _ _ _ iha.1 ihb.1
    rw [←jlinVal_mul] at h1
    refine ⟨h1,hp_mono (by omega) _ h1,allSub_mono (hp_mono ?_) _ iha.2,allSub_mono (hp_mono ?_) _ ihb.2⟩ <;>
      rw [jlinVal_mul] <;> omega
  | inv a k c ih =>
    have h1 := hp_inv u _ _ ih.1
    rw [←jlinVal_inv a k c] at h1
    exact ⟨h1,hp_mono (by omega) _ h1,allSub_mono (hp_mono (by rw [jlinVal_inv]; omega)) _ ih.2⟩

end ConvexUnfolding.SectionI.Con
