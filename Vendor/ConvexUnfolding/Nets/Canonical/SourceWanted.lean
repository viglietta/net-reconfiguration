module

public import ConvexUnfolding.Polyhedron.Source.SourceMassBounds
public import ConvexUnfolding.Nets.PropW.BoxCert

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The first backward source target lies in the compressed mass window

The proof follows the unchanged recursive source targets. Multiplying a
target by its source ordinate telescopes the backward weights exactly.
Only literal input positivity, balance, and the inherited coordinate bounds
are used. No source list or height family is numerically expanded.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.SourceWindow

open ConvexUnfolding.SectionC
open SourceTargets SourceTargetBounds SourcePlacement SourcePlacementInputs
  SourceConstructor SourceMassBounds CircuitBounds DyadicBounds

def weightedHead : List Target → Rat
  | [] => 0
  | r::_ => r.item.y*r.wanted

theorem weightedHead_cons (u : Rat) (T : Nat) (y : Rat) (r : Target) (rs : List Target)
    (hc : Consistent u T (r::rs)) (ho : Ordered y (r::rs)) :
    weightedHead (r::rs)=r.item.y*mass u T r.item+weightedHead rs := by
  have hy : r.item.y≠0 := by
    have := ordered_positive r.item.y rs ho.2
    grind
  have hr := hc.1
  cases rs with
  | nil =>
    change r.wanted=mass u T r.item+0 at hr
    change r.item.y*r.wanted=r.item.y*mass u T r.item+0
    grind
  | cons next rs =>
    change r.wanted=mass u T r.item+(next.item.y/r.item.y)*next.wanted at hr
    change r.item.y*r.wanted=r.item.y*mass u T r.item+next.item.y*next.wanted
    grind

theorem weightedHead_lower (u : Rat) (T : Nat) (lo y : Rat) (rs : List Target)
    (hu : 0≤u) (hT : 0<T) (hc : Consistent u T rs) (ho : Ordered y rs)
    (hl : ∀ r, r∈rs → lo≤r.item.y) : lo*sumMass u T rs≤weightedHead rs := by
  induction rs generalizing y with
  | nil => change lo*0≤0; grind
  | cons r rs ih =>
    have ht := ih r.item.y hc.2 ho.2 (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    have hm := mass_nonnegative u T r.item hu hT
    have hh := Rat.mul_le_mul_of_nonneg_right (hl r List.mem_cons_self) hm
    rw [weightedHead_cons u T y r rs hc ho]
    change lo*(mass u T r.item+sumMass u T rs)≤_
    grind

theorem source_y_window (N T L i : Nat) (hN : 0<N) (hT : 0<T) (hi : i<N) :
    0<literalSourceY N T L i ∧
      centerY*(1-epsilon T L)≤literalSourceY N T L i ∧
      literalSourceY N T L i≤centerY := by
  rw [literalSourceY_eq]
  have hb := sourceY_bounds N T L i hN hT hi
  have hf := index_fraction N i hN hi
  have he := epsilon_bounds T L hT
  have hc := fixed_center_bounds.1
  have hm := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hf.2) (Rat.le_of_lt he.1)
  have hm' := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt hc)
  refine ⟨hb.1,?_,hb.2⟩
  unfold sourceY
  grind

theorem indexed_source_y_window (N T L : Nat) (weights : List Nat) (hN : 0<N) (hT : 0<T)
    (i : Nat) (hi : i+weights.length≤N) :
    ∀ r, r∈indexedSources N T L i weights →
      0<r.y ∧ centerY*(1-epsilon T L)≤r.y ∧ r.y≤centerY := by
  induction weights generalizing i with
  | nil => intro r hr; cases hr
  | cons w ws ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact source_y_window N T L i hN hT (by simp only [List.length_cons] at hi; omega)
    · exact ih (i+1) (by simp only [List.length_cons] at hi; omega) r hr

theorem source_head_y (T L : Nat) (weights : List Nat) (r : Target) (rs : List Target)
    (hr : sourceTargets T L weights=r::rs) : r.item.y=centerY := by
  cases weights with
  | nil => cases hr
  | cons w ws =>
    have he := (List.cons.inj hr).1
    have hy := congrArg (fun t : Target => t.item.y) he
    simpa only [literalSourceY_eq,sourceY_first] using hy.symm

/-- The first wanted curvature differs from total requested mass by at most
the compression factor. Rounding is handled in the next module. -/
theorem source_target_window (T L : Nat) (weights : List Nat) (hN : 0<weights.length)
    (hT : 0<T) (hs : weights.sum=3*T) (r : Target) (rs : List Target)
    (hr : sourceTargets T L weights=r::rs) :
    3*SourcePlacementInputs.nu*(1-epsilon T L)≤r.wanted ∧
      r.wanted≤3*SourcePlacementInputs.nu := by
  have hc : Consistent SourcePlacementInputs.nu T (r::rs) := by
    rw [←hr]
    exact targets_consistent _ _ _
  have ho : Ordered rootY (r::rs) := by
    rw [←hr]
    exact targets_ordered _ _ _ _ (weightedSources_ordered T L weights hN hT)
  have hy := source_head_y T L weights r rs hr
  have hm : sumMass SourcePlacementInputs.nu T (r::rs)=3*SourcePlacementInputs.nu := by
    rw [←hr]
    exact source_sumMass T L weights hT hs
  have hl : ∀ s, s∈r::rs → centerY*(1-epsilon T L)≤s.item.y := by
    intro s hsm
    have hmem : s.item∈weightedSources T L weights := by
      rw [←targets_items SourcePlacementInputs.nu T (weightedSources T L weights)]
      apply List.mem_map.mpr
      refine ⟨s,?_,rfl⟩
      change s∈sourceTargets T L weights
      rw [hr]
      exact hsm
    exact (indexed_source_y_window weights.length T L weights hN hT 0 (by omega) s.item hmem).2.1
  have hlo := weightedHead_lower SourcePlacementInputs.nu T (centerY*(1-epsilon T L)) rootY
    (r::rs) (Rat.le_of_lt nu_positive) hT hc ho hl
  have hhi := (wanted_bounds SourcePlacementInputs.nu T rootY (r::rs)
    (Rat.le_of_lt nu_positive) hT hc ho r List.mem_cons_self).2.2
  rw [hm] at hlo hhi
  change centerY*(1-epsilon T L)*(3*SourcePlacementInputs.nu)≤r.item.y*r.wanted at hlo
  rw [hy] at hlo
  have hc0 := fixed_center_bounds.1
  have hci := Rat.le_of_lt (inverse_positive centerY hc0)
  have hmul := Rat.mul_le_mul_of_nonneg_left hlo hci
  have hcne : centerY≠0 := by grind
  have hcancel : 1/centerY*centerY=1 := by
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.inv_mul_cancel _ hcne
  simp only [←Rat.mul_assoc,hcancel,Rat.one_mul] at hmul
  exact ⟨by grind,hhi⟩

end ConvexUnfolding.SectionJ.Canonical.SourceWindow

#print axioms ConvexUnfolding.SectionJ.Canonical.SourceWindow.source_target_window
