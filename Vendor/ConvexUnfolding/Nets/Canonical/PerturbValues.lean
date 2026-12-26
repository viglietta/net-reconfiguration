module

public import ConvexUnfolding.Nets.Canonical.PerturbBudgets

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Nominal vertex and contact-row error algebra

The fixed source phase cancels exactly. Bounds are stated on the literal
cap value, root cap correction and propagated Killing coefficients.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionC.DyadicBounds

def correctedValue (cap rootCap : Q2) (ff phi : Rat × Q2) (p : Q2) : Q2 :=
  add2 cap (add2 (add2 ff.2 (sub2 phi.2 rootCap)) (scale2 (ff.1+phi.1) (J2 p)))

theorem correctedValue_lip (ca cb ra rb : Q2) (a b phi : Rat × Q2) (p : Q2)
    (E M P : Rat) (hP : 0≤P)
    (hc : n1 (sub2 ca cb)≤E) (hr : n1 (sub2 ra rb)≤E)
    (hm : coefficientDistance a b≤M) (hp : n1 p≤P) :
    n1 (sub2 (correctedValue ca ra a phi p) (correctedValue cb rb b phi p))≤
      2*E+(1+P)*M := by
  have he : sub2 (correctedValue ca ra a phi p) (correctedValue cb rb b phi p)=
      add2 (sub2 ca cb) (add2 (sub2 (sub2 a.2 b.2) (sub2 ra rb))
        (scale2 (a.1-b.1) (J2 p))) := by
    apply Prod.ext <;> simp only [correctedValue,sub2,add2,scale2] <;> grind
  rw [he]
  have ha0 := abs_nonneg' (a.1-b.1)
  have ht0 := n1_nonneg (sub2 a.2 b.2)
  have hom : (a.1-b.1).abs≤M := by unfold coefficientDistance at hm; grind
  have htr : n1 (sub2 a.2 b.2)≤M := by unfold coefficientDistance at hm; grind
  have hs := n1_smul_le_of (a.1-b.1) (J2 p) M P hom (by rw [n1_J]; exact hp)
  change n1 (scale2 (a.1-b.1) (J2 p))≤M*P at hs
  have h1 := n1_sub2 (sub2 a.2 b.2) (sub2 ra rb)
  have h2 := n1_add2 (sub2 (sub2 a.2 b.2) (sub2 ra rb)) (scale2 (a.1-b.1) (J2 p))
  have h3 := n1_add2 (sub2 ca cb)
    (add2 (sub2 (sub2 a.2 b.2) (sub2 ra rb)) (scale2 (a.1-b.1) (J2 p)))
  grind

def valueError (d : Rat) : Rat :=
  2*capError d+(1+geometryBudget)*(1798*localError d)

def rowConstant : Rat :=
  2*geometryBudget*(2*(320*geometryBudget^5)+
    (1+geometryBudget)*(1798*((2+3*geometryBudget*geometryBudget*(1+geometryBudget))*(320*geometryBudget^5))))

set_option maxRecDepth 10000 in
theorem rowConstant_bound : rowConstant≤power 60000 := by decide +kernel

theorem valueError_nonneg (d : Rat) (hd : 0≤d) : 0≤valueError d := by
  have hc := capError_nonneg d hd
  have hl := localError_nonneg d hd
  have hb := geometryBudget_one
  unfold valueError
  have hm := Rat.mul_nonneg (show 0≤1+geometryBudget by grind) (show 0≤1798*localError d by grind)
  grind

theorem row_budget (d : Rat) (hd : 0≤d) : 2*geometryBudget*valueError d≤power 60000*d := by
  have he : 2*geometryBudget*valueError d=rowConstant*d := by
    simp only [valueError,rowConstant,localError,capError]
    grind
  rw [he]
  exact Rat.mul_le_mul_of_nonneg_right rowConstant_bound hd

theorem row_value_error (axis ua ub va vb : Q2) (E P : Rat)
    (haxis : n1 axis≤P) (hu : n1 (sub2 ua ub)≤E) (hv : n1 (sub2 va vb)≤E) :
    (det2 axis (sub2 ua va)-det2 axis (sub2 ub vb)).abs≤2*P*E := by
  have he : det2 axis (sub2 ua va)-det2 axis (sub2 ub vb)=
      det2 axis (sub2 (sub2 ua ub) (sub2 va vb)) := by
    simp only [det2,sub2]
    grind
  rw [he]
  have hd : n1 (sub2 (sub2 ua ub) (sub2 va vb))≤2*E := by
    have h := n1_sub2 (sub2 ua ub) (sub2 va vb)
    grind
  have hb := abs_pdet_le_of axis (sub2 (sub2 ua ub) (sub2 va vb)) P (2*E) haxis hd
  change (det2 axis (sub2 (sub2 ua ub) (sub2 va vb))).abs≤P*(2*E) at hb
  grind

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.correctedValue_lip
#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.row_budget
