module

public import ConvexUnfolding.Nets.Tables.H1MarginChecks
public import ConvexUnfolding.Nets.Guards.H1Guard

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Uniform support bounds for the actual ancestor or sector selected by a fired
tag, with any curvatures inside the certified intervals. The row is expressed in integer
units. The physical normalized score divides it by the positive number
`m.den * 2^336 * 2^1024`. Mapping these nominal scores to perturbations of
the actual height and the face-field holonomy is a separate geometric step.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.H1Cert

private theorem h1_scaled_curv_bounds (z : Nat) (k : Rat)
    (hlo : h1CurvLower z ≤ k) (hhi : k ≤ h1CurvUpper z) :
    (h1CurvNumerator z : Rat) ≤ k*(h1CurvDen : Rat) ∧
    k*(h1CurvDen : Rat) ≤ (h1CurvNumerator z : Rat)+1 := by
  have hpos : (0 : Rat) < (h1CurvDen : Rat) := by decide +kernel
  have hn : (h1CurvDen : Rat) ≠ 0 := by grind
  have h1 := Rat.mul_le_mul_of_nonneg_right hlo (Rat.le_of_lt hpos)
  have h2 := Rat.mul_le_mul_of_nonneg_right hhi (Rat.le_of_lt hpos)
  simpa only [h1CurvLower, h1CurvUpper, Rat.div_mul_cancel hn] using And.intro h1 h2

private theorem h1_project_upper (v n : Int) (k : Rat) (hl : (n : Rat) ≤ k)
    (hu : k ≤ (n : Rat)+1) : (v : Rat)*k ≤ (h1ContributionCap v n : Rat) := by
  by_cases hv : 0 < v
  · have hp : (0 : Rat) ≤ (v : Rat) := by exact_mod_cast (show (0 : Int) ≤ v by omega)
    simpa only [h1ContributionCap, if_pos hv, Rat.intCast_mul, Rat.intCast_add,
      Rat.intCast_one] using Rat.mul_le_mul_of_nonneg_left hu hp
  · have hn : (0 : Rat) ≤ -(v : Rat) := by
      have : (v : Rat) ≤ (0 : Rat) := by exact_mod_cast (show v ≤ 0 by omega)
      grind
    have h := Rat.mul_le_mul_of_nonneg_left hl hn
    simp only [h1ContributionCap, if_neg hv, Rat.intCast_mul]
    grind

private theorem h1_sum_cap (vs : List Nat) (f : Nat → Rat) (g : Nat → Int)
    (h : ∀ z ∈ vs, f z ≤ (g z : Rat)) : (vs.map f).sum ≤ ((vs.map g).sum : Int) := by
  induction vs with
  | nil => simp
  | cons a as ih =>
    have ha := h a (by simp)
    have hs := ih (fun z hz => h z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, Rat.intCast_add]
    grind

open Classical in
noncomputable def h1SelectedRow (K : Nat → Rat) (m : H1Gram) (x y : Nat) (sgn : Int)
    (selected : Nat → Prop) : Rat :=
  ((List.range' 3 68).map fun z =>
    if selected z then (h1DotNumerator m x y z sgn : Rat) *
      (K z*(h1CurvDen : Rat)) else 0).sum

theorem h1_selected_row_le_cap (K : Nat → Rat)
    (hk : ∀ z, 3 ≤ z → z < 71 → h1CurvLower z ≤ K z ∧ K z ≤ h1CurvUpper z)
    (m : H1Gram) (x y inside outside : Nat)
    (sgn : Int) (selected : Nat → Prop)
    (hin : ∀ z ∈ members inside x, selected z)
    (hout : ∀ z ∈ members outside x, ¬ selected z) :
    h1SelectedRow K m x y sgn selected ≤ (h1RowCap m x y inside outside sgn : Rat) := by
  classical
  unfold h1SelectedRow h1RowCap
  apply h1_sum_cap
  intro z hz
  obtain ⟨hl,hh⟩ := List.mem_range'_1.mp hz
  have hz71 : z < 71 := by omega
  obtain ⟨hk0,hk1⟩ := h1_scaled_curv_bounds z (K z) (hk z hl hz71).1 (hk z hl hz71).2
  let v := h1DotNumerator m x y z sgn
  let k := K z*(h1CurvDen : Rat)
  let cap := h1ContributionCap v (h1CurvNumerator z)
  have hp : (v : Rat)*k ≤ (cap : Rat) := h1_project_upper _ _ _ hk0 hk1
  change (if selected z then (v : Rat)*k else 0) ≤ (h1SupportCap x inside outside z cap : Rat)
  by_cases he : z = x
  · subst z
    have hv : v=0 := by simp [v, h1DotNumerator]
    simp [hv, h1SupportCap]
  · have hne : (z == x) = false := by simpa using he
    have mem (bits : Nat) (hb : bits.testBit z = true) : z ∈ members bits x := by
      simp [members, hz71, hb, he]
    cases ho : outside.testBit z with
    | true => simp [h1SupportCap, hne, ho, hout z (mem _ ho)]
    | false =>
      cases hi : inside.testBit z with
      | true => simpa [h1SupportCap, hne, ho, hi, hin z (mem _ hi)] using hp
      | false =>
        have hmax : (cap : Rat) ≤ ((max 0 cap : Int) : Rat) := by
          exact_mod_cast (show cap ≤ max 0 cap by omega)
        have hzero : (0 : Rat) ≤ ((max 0 cap : Int) : Rat) := by
          exact_mod_cast (show (0 : Int) ≤ max 0 cap by omega)
        by_cases hs : selected z
        · simpa [h1SupportCap, hne, ho, hi, hs] using Rat.le_trans hp hmax
        · simpa [h1SupportCap, hne, ho, hi, hs] using hzero

theorem h1_fired_edge_margin (K : Nat → Rat)
    (hk : ∀ z, 3 ≤ z → z < 71 → h1CurvLower z ≤ K z ∧ K z ≤ h1CurvUpper z)
    (j : Nat) (hj : j < 13) (par : Nat → Nat)
    (t : Nat × Nat × Nat × Nat) (ht : t ∈ edgeTags) (hf : EdgeFires par t) :
    h1SelectedRow K (h1GramAt j) t.1 t.2.1 1 (Anc par t.1) <
      ((-((h1GramAt j).den*2^925) : Int) : Rat) := by
  have h := h1_selected_row_le_cap K hk (h1GramAt j) t.1 t.2.1 _ _ 1 _ hf.2.1 hf.2.2
  apply Lean.Grind.Preorder.lt_of_le_of_lt h
  exact_mod_cast h1_nominal_edge_cap j hj t ht

theorem h1_fired_hub_margins (K : Nat → Rat)
    (hk : ∀ z, 3 ≤ z → z < 71 → h1CurvLower z ≤ K z ∧ K z ≤ h1CurvUpper z)
    (j : Nat) (hj : j < 13) (par : Nat → Nat)
    (t : Nat × Nat × Nat) (ht : t ∈ hubTags) (hf : HubFires par t) :
    let m := h1GramAt j
    let sgn : Int := if t.1 == 1 then -1 else 1
    h1SelectedRow K m 3 4 sgn (Sec par t.1) < ((-(m.den*2^925) : Int) : Rat) ∧
    h1SelectedRow K m 3 14 sgn (Sec par t.1) < ((-(m.den*2^925) : Int) : Rat) := by
  obtain ⟨h4,h14⟩ := h1_nominal_hub_caps j hj t ht
  constructor
  · apply Lean.Grind.Preorder.lt_of_le_of_lt (h1_selected_row_le_cap K hk _ 3 4 _ _ _ _ hf.2.1 hf.2.2)
    exact_mod_cast h4
  · apply Lean.Grind.Preorder.lt_of_le_of_lt (h1_selected_row_le_cap K hk _ 3 14 _ _ _ _ hf.2.1 hf.2.2)
    exact_mod_cast h14

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_fired_edge_margin
#print axioms ConvexUnfolding.SectionJ.Registered.h1_fired_hub_margins
