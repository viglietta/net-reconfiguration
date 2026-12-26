module

public import ConvexUnfolding.Nets.Tables.H1ActualRows
public import ConvexUnfolding.Nets.Tables.H1PhysicalProjection

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Scores in reference-coordinate units. Multiplying the signed curvature of
the template-oriented face cycle by det(A)/|det(A)| gives the curvature
with the positive physical orientation, for either sign of det(A).
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

open Classical in
noncomputable def h1PhysicalScore (p : Nat → Q2) (k : Nat → Rat)
    (x y : Nat) (sgn : Int) (selected : Nat → Prop) : Rat :=
  ((List.range' 3 68).map (fun z =>
    if selected z then k z*((sgn : Rat)*dot2 (sub2 (p y) (p x)) (sub2 (p x) (p z))) else 0)).sum

private theorem h1_sum_right (zs : List Nat) (f : Nat → Rat) (t : Rat) :
    (zs.map f).sum*t = (zs.map (fun z => f z*t)).sum := by
  induction zs with
  | nil => simp [Rat.zero_mul]
  | cons z zs ih => simp only [List.map_cons,List.sum_cons,Rat.add_mul,ih]

private theorem h1_normalize_score (p : Nat → Q2) (k K : Nat → Rat) (r d : Rat) (m : H1Gram)
    (x y : Nat) (sgn : Int) (sel : Nat → Prop) (hd : d≠0)
    (hk : ∀ z, 3≤z → z<71 → k z=d⁻¹*(r*r*K z))
    (hp : ∀ z, 3≤z → z<71 →
      ((sgn : Rat)*dot2 (sub2 (p y) (p x)) (sub2 (p x) (p z)))*
          ((m.den : Rat)*(h1XYDen : Rat)*(h1XYDen : Rat)) =
        d.abs*(h1DotNumerator m x y z sgn : Rat)) :
    h1PhysicalScore p (fun z => (d/d.abs)*k z) x y sgn sel *
        (((m.den : Rat)*(h1XYDen : Rat)*(h1XYDen : Rat))*(h1CurvDen : Rat)) =
      h1SelectedRow K m x y sgn sel * (r*r) := by
  classical
  unfold h1PhysicalScore h1SelectedRow
  rw [h1_sum_right,h1_sum_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hz
  by_cases hs : sel z
  · simp only [if_pos hs,hk z hl hu]
    have hinv := Rat.mul_inv_cancel _ hd
    have hab : d.abs ≠ 0 := fun he => hd (Rat.abs_eq_zero_iff.mp he)
    have hia := Rat.mul_inv_cancel _ hab
    have h := hp z hl hu
    generalize ((sgn : Rat)*dot2 (sub2 (p y) (p x)) (sub2 (p x) (p z))) = t at h ⊢
    generalize ((m.den : Rat)*(h1XYDen : Rat)*(h1XYDen : Rat)) = f at h ⊢
    simp only [Rat.div_def]
    calc
      _ = (d*d⁻¹)*d.abs⁻¹*(r*r)*(K z)*(t*f)*(h1CurvDen : Rat) := by grind
      _ = _ := by rw [hinv,h]; grind
  · simp only [if_neg hs,Rat.zero_mul]

private theorem h1_physical_bound (s row r d : Rat) (den : Int) (hden : 0 < den)
    (hr : 0 < r*r) (hd : d=((den:Rat)*(h1XYDen : Rat)*(h1XYDen : Rat))*(h1CurvDen : Rat))
    (hs : s*d = row*(r*r)) (hrow : row < ((-(den*2^925) : Int) : Rat)) :
    s < -(r*r)/(2:Rat)^435 := by
  subst d
  have hden' : (0:Rat)<(den:Rat) := by exact_mod_cast hden
  have hXY : (0:Rat)<(h1XYDen:Rat) := by decide +kernel
  have hC : (0:Rat)<(h1CurvDen:Rat) := by decide +kernel
  have hscale := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hden' hXY) hXY) hC
  have hnum : (-(1:Rat)/(2:Rat)^435)*((h1XYDen:Rat)*(h1XYDen:Rat)*(h1CurvDen:Rat)) =
      -((2^925:Int):Rat) := by decide +kernel
  have he : (-(r*r)/(2:Rat)^435)*(((den:Rat)*(h1XYDen:Rat)*(h1XYDen:Rat))*(h1CurvDen:Rat)) =
      ((-(den*2^925):Int):Rat)*(r*r) := by
    simp only [Rat.intCast_neg,Rat.intCast_mul,Rat.div_def] at hnum ⊢
    calc
      _ = (r*r)*(den:Rat)*(-(1:Rat)*((2:Rat)^435)⁻¹*((h1XYDen:Rat)*(h1XYDen:Rat)*(h1CurvDen:Rat))) := by grind
      _ = _ := by rw [hnum]; grind
  have hh := (Rat.mul_lt_mul_right hr).mpr hrow
  apply (Rat.mul_lt_mul_right hscale).mp
  rw [hs,he]
  exact hh

private theorem h1_rsq_pos (i : W) (src : BinarySource.Source) (hi : BinarySource.parse i = some src)
    (j : Nat) :
    let r := (h1GuardSign j : Rat)*h1GuardRho j (inputParameters i)
    0 < r*r := by
  intro r
  have ht := ReliefSelection.Programs.srcT_pos hi
  have hT : (0:Rat)<(srcT i : Rat) := by exact_mod_cast (show 0<srcT i by omega)
  have hρ : 0 < h1GuardRho j (inputParameters i) := by
    change 0 < ((1:Rat)/(srcT i:Rat))/power (h1GuardPower j)
    simp only [Rat.div_def,Rat.one_mul]
    exact Rat.mul_pos (Rat.inv_pos.mpr hT) (Rat.inv_pos.mpr (power_pos _))
  have hρ2 := Rat.mul_pos hρ hρ
  by_cases hj : j<4
  · simpa only [r,h1GuardSign,if_pos hj,Rat.intCast_one,Rat.one_mul] using hρ2
  · simp only [r,h1GuardSign,if_neg hj,Rat.intCast_neg,Rat.intCast_one]
    grind only

theorem h1_actual_physical_scores (H : W → Nat) (i : W) (src : BinarySource.Source)
    (hi : BinarySource.parse i=some src) (o : Output) (ho : Con.reference H i=some o)
    (j : Nat) (hj : j<13) :
    let label := fun w => sourceShift (srcN i) (guardVertex (guardSpec j) w)
    let p := fun w => refP o (label w)
    let d := det2 (h1GuardU j) (h1GuardV j)
    let k := fun z => (d/d.abs)*starCurv p (h1Star z) (fun w => refH o (label w))
    let r := (h1GuardSign j : Rat)*h1GuardRho j (inputParameters i)
    (∀ par t, t ∈ edgeTags → EdgeFires par t →
      h1PhysicalScore p k t.1 t.2.1 1 (Anc par t.1) < -(r*r)/(2:Rat)^435) ∧
    (∀ par t, t ∈ hubTags → HubFires par t →
      let sign : Int := if t.1 == 1 then -1 else 1
      h1PhysicalScore p k 3 4 sign (Sec par t.1) < -(r*r)/(2:Rat)^435 ∧
      h1PhysicalScore p k 3 14 sign (Sec par t.1) < -(r*r)/(2:Rat)^435) := by
  intro label p d k r
  obtain ⟨K,hk,he,hh⟩ := h1_actual_fired_rows H i src hi o ho j hj
  have hd := of_decide_eq_true (List.all_eq_true.mp h1GuardDetChecks j (List.mem_range.mpr hj))
  have hG := List.all_eq_true.mp h1PhysicalGramChecks j (List.mem_range.mpr hj)
  simp only [h1PhysicalGramCheck,Bool.and_eq_true,decide_eq_true_eq] at hG
  have bound (x y : Nat) (hx : x<71) (hy : y<71) (sgn : Int) (sel : Nat → Prop)
      (hb : h1SelectedRow K (h1GramAt j) x y sgn sel < ((-((h1GramAt j).den*2^925):Int):Rat)) :
      h1PhysicalScore p k x y sgn sel < -(r*r)/(2:Rat)^435 := by
    apply h1_physical_bound _ _ _ _ _ hG.1.1.1.1 (h1_rsq_pos i src hi j) rfl _ hb
    exact h1_normalize_score p _ K r d _ x y sgn sel hd hk
      (fun z _ hz => h1_physical_projection H i src hi o ho j x y z sgn hj hx hy hz)
  constructor
  · intro par t ht hf
    have all : edgeTags.all (fun t => decide (t.1<71) && decide (t.2.1<71))=true := by decide +kernel
    have hb := List.all_eq_true.mp all t ht
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hb
    exact bound _ _ hb.1 hb.2 _ _ (he par t ht hf)
  · intro par t ht hf sign
    exact ⟨bound 3 4 (by decide) (by decide) sign _ (hh par t ht hf).1,
      bound 3 14 (by decide) (by decide) sign _ (hh par t ht hf).2⟩

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_actual_physical_scores
