module

public import ConvexUnfolding.Nets.Tables.H1ActualCurvature
public import ConvexUnfolding.Nets.Tables.H1MarginScores
public import ConvexUnfolding.Nets.Tables.H1FiredMargin

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The signed integer coefficient in a certified H1 row is the physical
projection of the two corresponding reference vectors, multiplied by the
positive scale determined by the guard. The equality retains the determinant
and both powers of the coordinate denominator.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W srcN)
open ConvexUnfolding.SectionI.H1Cert (guardSpec)
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

def h1PhysicalGramCheck (j : Nat) : Bool :=
  let u := h1GuardU j
  let v := h1GuardV j
  let d := (det2 u v).abs
  let m := h1GramAt j
  decide (0 < m.den) && decide (0 < d) &&
    decide (dot2 u u * (m.den : Rat) = d * (m.xx : Rat)) &&
    decide (dot2 u v * (m.den : Rat) = d * (m.xy : Rat)) &&
    decide (dot2 v v * (m.den : Rat) = d * (m.yy : Rat))

set_option maxRecDepth 20000 in
theorem h1PhysicalGramChecks : (List.range 13).all h1PhysicalGramCheck = true := by decide +kernel

private theorem h1_gram_dot (u v e w : Q2) (m : H1Gram) (d : Rat)
    (h1 : dot2 u u * (m.den : Rat) = d * (m.xx : Rat))
    (h2 : dot2 u v * (m.den : Rat) = d * (m.xy : Rat))
    (h3 : dot2 v v * (m.den : Rat) = d * (m.yy : Rat)) :
    dot2 (h1Linear u v e) (h1Linear u v w) * (m.den : Rat) =
      d*((m.xx*e.1+m.xy*e.2)*w.1 + (m.xy*e.1+m.yy*e.2)*w.2) := by
  calc
    _ = (dot2 u u*(m.den:Rat))*(e.1*w.1) +
      (dot2 u v*(m.den:Rat))*(e.1*w.2+e.2*w.1) +
      (dot2 v v*(m.den:Rat))*(e.2*w.2) := by simp only [h1Linear,dot2]; grind
    _ = _ := by rw [h1,h2,h3]; grind

private theorem h1_num_diff (x y : Nat) :
    (sub2 (h1TemplatePoint y) (h1TemplatePoint x)).1 * (h1XYDen : Rat) =
      ((h1TemplateRow y).1 : Rat) - ((h1TemplateRow x).1 : Rat) ∧
    (sub2 (h1TemplatePoint y) (h1TemplatePoint x)).2 * (h1XYDen : Rat) =
      ((h1TemplateRow y).2.1 : Rat) - ((h1TemplateRow x).2.1 : Rat) := by
  have hn : (h1XYDen : Rat) ≠ 0 := by decide +kernel
  have hi := Rat.mul_inv_cancel _ hn
  simp only [h1TemplatePoint,sub2,Rat.div_def]
  grind

theorem h1_physical_projection (H : W → Nat) (input : W) (src : BinarySource.Source)
    (hi : BinarySource.parse input = some src) (o : Output) (ho : Con.reference H input=some o)
    (j x y z : Nat) (sgn : Int) (hj : j < 13) (hx : x < 71) (hy : y < 71) (hz : z < 71) :
    let p := fun w => refP o (sourceShift (srcN input) (guardVertex (guardSpec j) w))
    let m := h1GramAt j
    ((sgn : Rat)*dot2 (sub2 (p y) (p x)) (sub2 (p x) (p z)))*
        ((m.den : Rat)*(h1XYDen : Rat)*(h1XYDen : Rat)) =
      (det2 (h1GuardU j) (h1GuardV j)).abs * (h1DotNumerator m x y z sgn : Rat) := by
  intro p m
  let u := h1GuardU j
  let v := h1GuardV j
  let d := (det2 u v).abs
  let e := sub2 (h1TemplatePoint y) (h1TemplatePoint x)
  let w := sub2 (h1TemplatePoint x) (h1TemplatePoint z)
  let D : Rat := h1XYDen
  have hP := TheoremT.actual_footprint H input src hi o ho
  have he (z') (h : z' < 71) : p z'=h1Image (h1GuardOrigin j) u v (h1TemplatePoint z') :=
    (hP _ (h1_guard_vertex_lt j z' hj h)).trans (h1_footprint_image j z' hj h)
  rw [he y hy, he x hx, he z hz, h1_image_sub, h1_image_sub]
  have hG := List.all_eq_true.mp h1PhysicalGramChecks j (List.mem_range.mpr hj)
  simp only [h1PhysicalGramCheck,Bool.and_eq_true,decide_eq_true_eq] at hG
  have hd := h1_gram_dot u v e w m d hG.1.1.2 hG.1.2 hG.2
  change ((sgn : Rat)*dot2 (h1Linear u v e) (h1Linear u v w)) * ((m.den : Rat)*D*D) = _
  calc
    _ = (sgn : Rat)*(dot2 (h1Linear u v e) (h1Linear u v w)*(m.den : Rat))*D*D := by grind
    _ = d*(sgn : Rat)*(((m.xx:Rat)*(e.1*D)+(m.xy:Rat)*(e.2*D))*(w.1*D) +
        ((m.xy:Rat)*(e.1*D)+(m.yy:Rat)*(e.2*D))*(w.2*D)) := by rw [hd]; grind
    _ = _ := by
      rw [(h1_num_diff x y).1,(h1_num_diff x y).2,(h1_num_diff z x).1,(h1_num_diff z x).2]
      simp only [h1DotNumerator,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub]
      grind

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_physical_projection
