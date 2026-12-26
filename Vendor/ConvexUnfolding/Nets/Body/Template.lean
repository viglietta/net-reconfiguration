module

public import ConvexUnfolding.Nets.Body.AbsAnnotate

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Expression templates and a linear bound on `annotate` through a template

Module `ConvexUnfolding.Nets.Body.Template`, namespace `ConvexUnfolding.SectionI.Con`.

A `Tmpl` is an `Expr` with holes; every inversion node carries a reciprocal-exponent budget
`k·R + c` in a symbolic parameter `R`. `Tmpl.fill h` substitutes expressions for the holes.

* `UB a B`: every majorant exponent of the annotation `a` is `≤ B` (or `none`) and `a.domain ≤ B`.
* `Tmpl.lin t = (α, γ, β)`: coefficients computed by recursion on `t`.
* `InvOK h R t`: at every inversion node the actual reference value `v` of the filled operand is
  nonzero and `reciprocalExponent v ≤ k·R + c`.
* **`lin_sound`**: if every hole's `annotate` is `UB … U` and `InvOK h R t`, then
  `annotate (t.fill h) = some a` with `UB a (α·U + γ·R + β)`.

This is the per-birth growth bound used for the fixed part of `size_bounds`.
No statement about the actual construction is made here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.AnalyticCircuit ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)

/-- Expression templates. -/
inductive Tmpl where
  | const (q : Rat)
  | param
  | hole (i : Nat)
  | neg (a : Tmpl)
  | add (a b : Tmpl)
  | mul (a b : Tmpl)
  | inv (a : Tmpl) (k c : Nat)
  deriving Repr

instance : OfNat Tmpl n := ⟨Tmpl.const n⟩
instance : Add Tmpl := ⟨Tmpl.add⟩
instance : Mul Tmpl := ⟨Tmpl.mul⟩
instance : Neg Tmpl := ⟨Tmpl.neg⟩
instance : Sub Tmpl := ⟨fun a b => a + -b⟩

/-- Division with the budget `k·R + c` for the divisor. -/
def Tmpl.dv (a b : Tmpl) (k c : Nat) : Tmpl := a * Tmpl.inv b k c

/-- Substitute expressions for holes. -/
def Tmpl.fill (h : Nat → Expr) : Tmpl → Expr
  | .const q => .const q
  | .param => .param
  | .hole i => h i
  | .neg a => .neg (a.fill h)
  | .add a b => .add (a.fill h) (b.fill h)
  | .mul a b => .mul (a.fill h) (b.fill h)
  | .inv a _ _ => .inv (a.fill h)

/-- Uniform bound `B` on an annotation. -/
def UB (a : Annotation) (B : Nat) : Prop :=
  MLe a.bounds.value (some B) ∧ MLe a.bounds.first (some B) ∧ MLe a.bounds.second (some B) ∧ a.domain≤B

/-- Linear coefficients `(α, γ, β)`. -/
def Tmpl.lin : Tmpl → Nat × Nat × Nat
  | .const q => (0,0,(magnitudeExponent q).getD 0)
  | .param => (0,0,0)
  | .hole _ => (1,0,0)
  | .neg a => a.lin
  | .add a b => (a.lin.1+b.lin.1,a.lin.2.1+b.lin.2.1,a.lin.2.2+b.lin.2.2+1)
  | .mul a b => (a.lin.1+b.lin.1,a.lin.2.1+b.lin.2.1,a.lin.2.2+b.lin.2.2+3)
  | .inv a k c => (2*a.lin.1,2*a.lin.2.1+3*k,2*a.lin.2.2+3*c+5)

/-- Value of a linear form. -/
def linVal (l : Nat × Nat × Nat) (U R : Nat) : Nat := l.1*U+l.2.1*R+l.2.2

/-- Inversion obligations. -/
def InvOK (h : Nat → Expr) (R : Nat) : Tmpl → Prop
  | .const _ => True
  | .param => True
  | .hole _ => True
  | .neg a => InvOK h R a
  | .add a b => InvOK h R a ∧ InvOK h R b
  | .mul a b => InvOK h R a ∧ InvOK h R b
  | .inv a k c => InvOK h R a ∧ (totalJet (a.fill h)).value≠0 ∧
      reciprocalExponent (totalJet (a.fill h)).value≤k*R+c

theorem mle_some_le {a : Option Nat} {B C : Nat} (h : MLe a (some B)) (hBC : B≤C) : MLe a (some C) := by
  cases a <;> simp_all [MLe] <;> omega

theorem ub_mono {a : Annotation} {B C : Nat} (h : UB a B) (hBC : B≤C) : UB a C :=
  ⟨mle_some_le h.1 hBC,mle_some_le h.2.1 hBC,mle_some_le h.2.2.1 hBC,Nat.le_trans h.2.2.2 hBC⟩

theorem mle_esum_ub {a b : Option Nat} {A B : Nat} (ha : MLe a (some A)) (hb : MLe b (some B)) :
    MLe (esum a b) (some (max A B+1)) := by
  cases a <;> cases b <;> simp_all [MLe,esum] <;> omega

theorem mle_eprod_ub {a b : Option Nat} {A B : Nat} (ha : MLe a (some A)) (hb : MLe b (some B)) :
    MLe (eprod a b) (some (A+B)) := by
  cases a <;> cases b <;> simp_all [MLe,eprod] <;> omega

theorem mle_esum3_ub {a b c : Option Nat} {A B C : Nat} (ha : MLe a (some A)) (hb : MLe b (some B))
    (hc : MLe c (some C)) : MLe (esum3 a b c) (some (max A (max B C)+2)) := by
  cases a <;> cases b <;> cases c <;> simp_all [MLe,esum3,esum] <;> omega

theorem ub_add {a b : Annotation} {A B : Nat} (ha : UB a A) (hb : UB b B) : UB (a.add b) (A+B+1) := by
  refine ⟨mle_some_le (mle_esum_ub ha.1 hb.1) (by omega),mle_some_le (mle_esum_ub ha.2.1 hb.2.1) (by omega),
    mle_some_le (mle_esum_ub ha.2.2.1 hb.2.2.1) (by omega),?_⟩
  simp only [Annotation.add]; have := ha.2.2.2; have := hb.2.2.2; omega

theorem ub_mul {a b : Annotation} {A B : Nat} (ha : UB a A) (hb : UB b B) : UB (a.mul b) (A+B+3) := by
  refine ⟨mle_some_le (mle_eprod_ub ha.1 hb.1) (by omega),?_,?_,?_⟩
  · exact mle_some_le (mle_esum_ub (mle_eprod_ub ha.2.1 hb.1) (mle_eprod_ub ha.1 hb.2.1)) (by omega)
  · have h1 : MLe (eprod (some 1) (eprod a.bounds.first b.bounds.first)) (some (1+(A+B))) :=
      mle_eprod_ub (mle_refl _) (mle_eprod_ub ha.2.1 hb.2.1)
    exact mle_some_le (mle_esum3_ub (mle_eprod_ub ha.2.2.1 hb.1) h1 (mle_eprod_ub ha.1 hb.2.2.1)) (by omega)
  · simp only [Annotation.mul]; have := ha.2.2.2; have := hb.2.2.2; omega

theorem ub_inv {a : Annotation} {A rho : Nat} (ha : UB a A) (hr : reciprocalExponent a.jet.value≤rho) :
    UB a.inv (2*A+3*rho+5) := by
  have hm : reciprocalExponent a.jet.value+1≤rho+1 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · show MLe (some (reciprocalExponent a.jet.value+1)) _
    simp [MLe]; omega
  · exact mle_some_le (mle_eprod_ub ha.2.1 (mle_refl (some (2*(reciprocalExponent a.jet.value+1)))))
      (by omega)
  · have h1 := mle_eprod_ub (mle_refl (some 1)) (mle_eprod_ub ha.2.1 (mle_eprod_ub ha.2.1
      (mle_refl (some (3*(reciprocalExponent a.jet.value+1))))))
    have h2 := mle_eprod_ub ha.2.2.1 (mle_refl (some (2*(reciprocalExponent a.jet.value+1))))
    exact mle_some_le (mle_esum_ub h1 h2) (by omega)
  · show signDomain a≤_
    unfold signDomain
    have hd := ha.2.2.2
    have hf := ha.2.1
    revert hf
    cases a.bounds.first <;> simp [MLe] <;> omega

theorem annotate_jet_eq (e : Expr) (a : Annotation) (ha : annotate e=some a) : a.jet=totalJet e :=
  ((jet_safe e a.jet (annotate_sound e a ha).1).2).symm

theorem ub_const (q : Rat) : UB (Annotation.constant q) ((magnitudeExponent q).getD 0) := by
  refine ⟨?_,by simp [Annotation.constant,MLe],by simp [Annotation.constant,MLe],by simp [Annotation.constant]⟩
  simp only [Annotation.constant]
  cases magnitudeExponent q <;> simp [MLe]

/-- **Linear bound through a template.** -/
theorem lin_sound (h : Nat → Expr) (U R : Nat)
    (hh : ∀ i, ∃ a, annotate (h i)=some a ∧ UB a U) :
    ∀ t : Tmpl, InvOK h R t → ∃ a, annotate (t.fill h)=some a ∧ UB a (linVal t.lin U R)
  | .const q, _ => ⟨_,rfl,by simpa [linVal,Tmpl.lin] using ub_const q⟩
  | .param, _ => ⟨_,rfl,by
      refine ⟨by simp [Annotation.parameter,MLe],by simp [Annotation.parameter,MLe],
        by simp [Annotation.parameter,MLe],by simp [Annotation.parameter]⟩⟩
  | .hole i, _ => by
      obtain ⟨a,ha,hb⟩ := hh i
      exact ⟨a,ha,ub_mono hb (by simp [linVal,Tmpl.lin])⟩
  | .neg t, hi => by
      obtain ⟨a,ha,hb⟩ := lin_sound h U R hh t hi
      exact ⟨a.neg,by simp [Tmpl.fill,annotate,ha],by simpa [linVal,Tmpl.lin,UB,Annotation.neg] using hb⟩
  | .add s t, hi => by
      obtain ⟨a,ha,hab⟩ := lin_sound h U R hh s hi.1
      obtain ⟨b,hb,hbb⟩ := lin_sound h U R hh t hi.2
      refine ⟨a.add b,by simp [Tmpl.fill,annotate,ha,hb],ub_mono (ub_add hab hbb) ?_⟩
      simp only [linVal,Tmpl.lin]
      rw [Nat.add_mul,Nat.add_mul]; omega
  | .mul s t, hi => by
      obtain ⟨a,ha,hab⟩ := lin_sound h U R hh s hi.1
      obtain ⟨b,hb,hbb⟩ := lin_sound h U R hh t hi.2
      refine ⟨a.mul b,by simp [Tmpl.fill,annotate,ha,hb],ub_mono (ub_mul hab hbb) ?_⟩
      simp only [linVal,Tmpl.lin]
      rw [Nat.add_mul,Nat.add_mul]; omega
  | .inv t k c, hi => by
      obtain ⟨a,ha,hab⟩ := lin_sound h U R hh t hi.1
      have hj := annotate_jet_eq _ a ha
      have hz : a.jet.value≠0 := by rw [hj]; exact hi.2.1
      have hr : reciprocalExponent a.jet.value≤k*R+c := by rw [hj]; exact hi.2.2
      refine ⟨a.inv,by simp [Tmpl.fill,annotate,ha,hz],ub_mono (ub_inv hab hr) ?_⟩
      simp only [linVal,Tmpl.lin]
      have e1 : (2*t.lin.2.1+3*k)*R=2*(t.lin.2.1*R)+3*(k*R) := by
        rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
      have e2 : 2*t.lin.1*U=2*(t.lin.1*U) := Nat.mul_assoc _ _ _
      rw [e1,e2]
      omega

end ConvexUnfolding.SectionI.Con
