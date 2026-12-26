module

public import ConvexUnfolding.Nets.Tables.H1TightIntervals
public import ConvexUnfolding.Nets.Canonical.PerturbGradient

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

A simultaneous, independently chosen error of at most 2^(-2048) at each
template vertex preserves all 68 registered curvature intervals. The proof
uses the actual coordinate grid, the face gradient bound, and bilinearity
of the directed curvature sum.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.H1Cert (templateFaces)
open ConvexUnfolding.SectionI.HGT (qsum)
open ConvexUnfolding.SectionJ.Canonical.Perturb (gradient_bound)

private theorem h1_abs_sum_bound {α : Type} (l : List α) (g : α → Rat) (b : Rat)
    (h : ∀ x ∈ l, (g x).abs ≤ b) : (qsum (l.map g)).abs ≤ (l.length : Rat)*b := by
  induction l with
  | nil => change (0 : Rat).abs ≤ 0*b; simp only [Rat.abs_zero, Rat.zero_mul, Rat.le_refl]
  | cons a as ih =>
    have ha := h a (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    have habs := abs_add_le (g a) (qsum (as.map g))
    simp only [List.map_cons, qsum_cons', List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
    grind

private theorem h1_curvB_bound (P : Nat → Q2) (fs : List (Nat × Nat × Nat))
    (H K : Nat → Rat) (U V : Rat) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hH : ∀ f ∈ fs, n1 (gradient P H f) ≤ U)
    (hK : ∀ f ∈ fs, n1 (gradient P K f) ≤ V) (hlen : (cycPairs fs).length ≤ 137) :
    (curvB P fs H K).abs ≤ 137*(U*V) := by
  let row := fun (p : (Nat × Nat × Nat) × (Nat × Nat × Nat)) =>
    det2 (gradient P H p.1) (gradient P K p.2)
  have hrow (p) (hp : p ∈ cycPairs fs) : (row p).abs ≤ U*V := by
    obtain ⟨h1,h2⟩ := mem_cycPairs _ _ hp
    have hdet := det_abs_le (gradient P H p.1) (gradient P K p.2)
    have hfirst := Rat.mul_le_mul_of_nonneg_right (hH _ h1) (n1_nonneg (gradient P K p.2))
    have hsecond := Rat.mul_le_mul_of_nonneg_left (hK _ h2) hU
    exact Rat.le_trans hdet (Rat.le_trans hfirst hsecond)
  have hs := h1_abs_sum_bound (cycPairs fs) row (U*V) hrow
  have hn : ((cycPairs fs).length : Rat) ≤ 137 := by exact_mod_cast hlen
  have hl := Rat.mul_le_mul_of_nonneg_right hn (Rat.mul_nonneg hU hV)
  have hp := le_abs (qsum ((cycPairs fs).map row))
  have hm := neg_abs_le (qsum ((cycPairs fs).map row))
  have h0 := Rat.mul_nonneg hU hV
  change (qsum ((cycPairs fs).map row)/2).abs ≤ _
  apply abs_le_of <;> grind

/-- The original enclosure survives every allowed profile, uniformly in the
choice of values at all 71 labels. -/
theorem h1_perturbed_template_curvature (z : Nat) (hl : 3 ≤ z) (hh : z < 71)
    (E : Nat → Rat) (hE : ∀ w, w < 71 → (E w).abs ≤ 1/(2:Rat)^2048) :
    let k := starCurv h1TemplatePoint (h1Star z) (fun w => h1TemplateHeight w+E w)
    h1CurvLower z ≤ k ∧ k ≤ h1CurvUpper z := by
  let fs := h1Star z
  let P := h1TemplatePoint
  let H := h1TemplateHeight
  let δ : Rat := 1/2^1700
  have hδ : (0 : Rat) ≤ δ := by decide +kernel
  obtain ⟨hmem,hlen⟩ := h1_star_geometry z hl hh
  have budgets (f) (hf : f ∈ fs) := List.all_eq_true.mp h1FaceBudgets f (hmem f hf)
  have hH (f) (hf : f ∈ fs) : n1 (gradient P H f) ≤ 16 := by
    have hb := budgets f hf
    simp only [h1FaceBudget, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.2
  have herr (f) (hf : f ∈ fs) : n1 (gradient P E f) ≤ δ := by
    have hb := budgets f hf
    simp only [h1FaceBudget, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hu⟩,hv⟩,_⟩,hi⟩,_⟩ := hb
    have he := gradient_bound P E f (1/(2:Rat)^2048) 2 ((2:Rat)^336)
      ⟨hE _ ha,hE _ hb,hE _ hc⟩ hu hv hi
    exact Rat.le_trans he (by decide +kernel)
  have he1 := h1_curvB_bound P fs H E 16 δ (by decide) hδ hH herr hlen
  have he2 := h1_curvB_bound P fs E H δ 16 hδ (by decide) herr hH hlen
  have he3 := h1_curvB_bound P fs E E δ δ hδ hδ herr herr hlen
  have hres : 137*(16*δ) + 137*(δ*16) + 137*(δ*δ) ≤ 1/(2:Rat)^1100 := by decide +kernel
  have p1 := le_abs (curvB P fs H E)
  have n1' := neg_abs_le (curvB P fs H E)
  have p2 := le_abs (curvB P fs E H)
  have n2 := neg_abs_le (curvB P fs E H)
  have p3 := le_abs (curvB P fs E E)
  have n3 := neg_abs_le (curvB P fs E E)
  obtain ⟨hk1,hk2⟩ := h1_tight_bounds z hl hh
  change h1CurvLower z+1/(2:Rat)^1100 ≤ curvB P fs H H at hk1
  change curvB P fs H H ≤ h1CurvUpper z-1/(2:Rat)^1100 at hk2
  change h1CurvLower z ≤ curvB P fs (fun w => H w+E w) (fun w => H w+E w) ∧
    curvB P fs (fun w => H w+E w) (fun w => H w+E w) ≤ h1CurvUpper z
  rw [curvB_addL P fs H E, curvB_addR P fs H H E, curvB_addR P fs E H E]
  constructor <;> grind only

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_perturbed_template_curvature
