module

public import ConvexUnfolding.Nets.TheoremT.ExteriorCandidateSupport

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# An extremal supporting edge with a positive contact row

Moving a supporting direction parallel to the field jump preserves its row.
The first constraint hit determines an actual incident edge and preserves
the sign of every support inequality.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext

theorem first_constraint {L : List Q2} (A B : Q2 → Rat) (ha : ∀ x∈L, 0≤A x)
    (hn : ∃ x∈L, B x<0) :
    ∃ (v : Q2) (step : Rat), v∈L ∧ B v<0 ∧
      A v+step*B v=0 ∧ ∀ x∈L, 0≤A x+step*B x := by
  let neg := L.filter (fun x => decide (B x<0))
  let ratio := fun x => A x/(-B x)
  let l := neg.map ratio
  obtain ⟨z,hz,hz'⟩ := hn
  have hzmem : ratio z∈l := List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,decide_eq_true hz'⟩,rfl⟩
  let step := minL l
  obtain ⟨v,hv,he⟩ := List.mem_map.mp (SectionJ.Canonical.minL_mem l (fun h => List.not_mem_nil (h ▸ hzmem)))
  obtain ⟨hv,hv'⟩ := List.mem_filter.mp hv
  have hneg : B v<0 := _root_.of_decide_eq_true hv'
  have hpos : 0< -B v := by grind
  have eq : step*(-B v)=A v := by
    change minL l*(-B v)=_
    rw [←he]; exact Rat.div_mul_cancel (Rat.ne_of_gt hpos)
  have stepNonneg : 0≤step := Rat.le_of_mul_le_mul_right (by rw [Rat.zero_mul,eq]; exact ha v hv) hpos
  refine ⟨v,step,hv,hneg,by grind,?_⟩
  intro u hu
  by_cases hlt : B u<0
  · have mem : ratio u∈l := List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,decide_eq_true hlt⟩,rfl⟩
    have h1 : step≤ratio u := (fold_min_bounds l (l.headD 0)).2 _ mem
    have hp : 0< -B u := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
    have h3 : ratio u*(-B u)=A u := Rat.div_mul_cancel (Rat.ne_of_gt hp)
    grind
  · have := Rat.mul_nonneg stepNonneg (Rat.not_lt.mp hlt)
    have := ha u hu
    grind

theorem det_scaled_pair (a b c : Q2) (r : Rat) :
    det2 (add2 a (scale2 r b)) c=det2 a c+r*det2 b c := by unfold det2 add2 scale2; grind

theorem positive_boundary_direction (L : List Q2) (d U : Q2)
    (hp : 0<det2 d U) (hs : ∀ u∈L, 0≤det2 d u)
    (hn : ∃ u∈L, det2 U u≠0) :
    ∃ u∈L, ∃ sg : Rat, (sg=1 ∨ sg= -1) ∧ 0<det2 (scale2 sg u) U ∧
      ∀w∈L, 0≤det2 (scale2 sg u) w := by
  obtain ⟨v,hv,hn⟩ := hn
  obtain ⟨sg,hsg,hb⟩ : ∃sg : Rat, (sg=1 ∨ sg= -1) ∧ det2 (scale2 sg U) v<0 := by
    by_cases hh : det2 U v<0
    · exact ⟨1,Or.inl rfl,by unfold det2 scale2 at *; grind⟩
    · exact ⟨-1,Or.inr rfl,by unfold det2 scale2 at *; grind⟩
  let D := scale2 sg U
  obtain ⟨u,step,hu,hdec,htight,hall⟩ := first_constraint (det2 d) (det2 D) hs ⟨v,hv,hb⟩
  let e := add2 d (scale2 step D)
  let q := scale2 sg u
  have eq : det2 e u=0 := (det_scaled_pair d D u step).trans htight
  have same : det2 e U=det2 d U := by unfold e D det2 add2 scale2; grind
  have hq : 0<det2 q U := by
    change 0<det2 (scale2 sg u) U
    change det2 (scale2 sg U) u<0 at hdec
    unfold det2 scale2 at hdec ⊢; grind
  refine ⟨u,hu,sg,hsg,hq,?_⟩
  intro z hz
  have hle : 0≤det2 e z := by change 0≤det2 (add2 d (scale2 step D)) z; rw [det_scaled_pair]; exact hall z hz
  have zq : det2 e q=0 := by
    change det2 e (scale2 sg u)=0
    unfold det2 scale2; unfold det2 at eq; grind
  have id : det2 e U*det2 q z=det2 q U*det2 e z := by
    have id : det2 e U*det2 q z=det2 q U*det2 e z+det2 e q*det2 U z := by unfold det2; grind
    rw [id,zq]; grind
  apply Rat.le_of_mul_le_mul_left (c:=det2 e U) _ (by rw [same]; exact hp)
  rw [Rat.mul_zero,id]
  exact Rat.mul_nonneg (Rat.le_of_lt hq) hle

#print axioms positive_boundary_direction
end ConvexUnfolding.SectionK.ExteriorSAT
