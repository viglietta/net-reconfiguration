module

public import ConvexUnfolding.Nets.Canonical.PerturbRun
public import ConvexUnfolding.Nets.Canonical.PerturbValues
public import ConvexUnfolding.Nets.Canonical.SelectedCaps
public import ConvexUnfolding.Nets.Tables.NominalSlotMeaning

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Stability of the unchanged canonical nominal field

An exact baseline slot recurrence controls the actual selected-height run.
The concrete recurrence certificate is supplied by the final X1 join.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem selected_propagate_from_recurrences
    (F : Nat → Nat → Rat × Q2)
    (hroot : ∀ c, c<3 → ∀ s, s<9 → F s (canonicalRoot c)=(0,(0,0)))
    (hrec : ∀ f gab, gab∈adjOf (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) f →
      ∀ s, s<9 → newField (slotValue (canonicalCapSlot s) (F s) f) (canonicalCapSlot s)
        (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)) gab=F s gab.1)
    (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o)
    (hgeom : ∀ q, q<1797 → geometryCheck q=true)
    (c : Nat) (hc : c<3) (q : Nat) (v : Rat × Q2)
    (hv : (propagate CanB.footP (selectedHeight x o) 1 (layoutOf CanB.footP 1 CanB.e0)
      (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) (canonicalRoot c)).getD q none=some v) :
    coefficientDistance v (weightedField F (inputParameters x) q)≤
      1798*localError (heightError (srcN x) (srcT x)) := by
  have hT : 1≤srcT x := by
    rw [Interface.srcT_of_parse hx]
    exact ReliefSelection.sourceT_pos src hx
  apply propagate_within CanB.footP (selectedHeight x o) (baseHeight 1 (inputParameters x)) 1
    (layoutOf CanB.footP 1 CanB.e0) (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0))
    (weightedField F (inputParameters x)) _
    (localError_nonneg _ (heightError_bounds (srcN x) (srcT x) hT).1)
    (selectedHinges_faces 1 CanB.e0 _) _ canonical_adj_edge_ne
    (selected_local_error H x src hx o ho hgeom) (canonicalRoot c) (canonicalRoot_lt c hc)
    (weightedField_zero F (inputParameters x) (canonicalRoot c)
      (hroot c hc)) q v hv
  intro f gab hm
  have hb := adjOf_both_lt _ (selectedHinges_faces 1 CanB.e0 _) f gab hm
  exact canonical_weighted_recurrence F (inputParameters x) f gab hb.1 hb.2
    (hrec f gab hm)

theorem canonical_fieldOf_propagated (H : Nat → Rat) (q : Nat) (hq : q<1797)
    (ff : Rat × Q2)
    (hv : (propagate CanB.footP H 1 (layoutOf CanB.footP 1 CanB.e0)
      (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) (canonicalRoot (canonicalComponent q))).getD q none=some ff) :
    CanB.fieldOf CanB.footP H nuC circumC 1 CanB.e0 q=some
      (ff.1+(canonicalPhase nuC circumC (canonicalComponent q)).1,
        add2 ff.2 (sub2 (canonicalPhase nuC circumC (canonicalComponent q)).2
          (capS CanB.footP H 1 (layoutOf CanB.footP 1 CanB.e0)
            (canonicalRoot (canonicalComponent q)) (CanB.footP (canonicalComponent q))))) := by
  unfold CanB.fieldOf
  rw [fieldWith_at_selected _ _ _ _ q (canonicalComponent q) (canonicalComponent_lt q) ff
    (canonical_component_find CanB.footP H 1 (layoutOf CanB.footP 1 CanB.e0) q hq) hv,
    canonicalPhase_actual nuC circumC (canonicalComponent q),
    lP_port CanB.footP 1 _ _ (canonicalComponent_lt q)]

theorem port_point_bound (c : Nat) (hc : c<3) : n1 (CanB.footP c)≤geometryBudget := by
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem selected_value_base_from_recurrences
    (F : Nat → Nat → Rat × Q2)
    (hroot : ∀ c, c<3 → ∀ s, s<9 → F s (canonicalRoot c)=(0,(0,0)))
    (hrec : ∀ f gab, gab∈adjOf (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) f →
      ∀ s, s<9 → newField (slotValue (canonicalCapSlot s) (F s) f) (canonicalCapSlot s)
        (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)) gab=F s gab.1)
    (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o)
    (hgeom : ∀ q, q<1797 → geometryCheck q=true)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    n1 (sub2 (CanB.valueOf CanB.footP (selectedHeight x o) nuC circumC 1 CanB.e0 q k.val)
      (CanB.valueOf CanB.footP (baseHeight 1 (inputParameters x)) nuC circumC 1 CanB.e0 q k.val))≤
        valueError (heightError (srcN x) (srcT x)) := by
  let c := canonicalComponent q
  let FF := weightedField F (inputParameters x)
  have hc : c<3 := canonicalComponent_lt q
  have hs := (canonical_propagate_isSome_iff CanB.footP (selectedHeight x o) 1
    (layoutOf CanB.footP 1 CanB.e0) c hc q hq).mpr rfl
  obtain ⟨ff,hff⟩ := Option.isSome_iff_exists.mp hs
  have hdist := selected_propagate_from_recurrences F hroot hrec H x src hx o ho hgeom c hc q ff hff
  have hfield := canonical_fieldOf_propagated (selectedHeight x o) q hq ff hff
  have hbase := canonical_fieldOf_slots F (inputParameters x) nuC circumC
    hroot hrec q hq
  unfold CanB.valueOf
  rw [hfield,hbase]
  simp only [Option.getD_some]
  rw [triList_getD_labelAt _ k,←canonicalPoint_actual q k]
  have hp := geometryCheck_point q (hgeom q hq) k.val k.isLt
  have hcp := selected_cap_error H x src hx o ho q hq (hgeom q hq) (canonicalPoint q k.val) hp
  have hrp := selected_cap_error H x src hx o ho (canonicalRoot c) (canonicalRoot_lt c hc)
    (hgeom (canonicalRoot c) (canonicalRoot_lt c hc)) (CanB.footP c) (port_point_bound c hc)
  have hb : 0≤geometryBudget := by have := geometryBudget_one; grind
  exact correctedValue_lip _ _ _ _ ff (FF q) (canonicalPhase nuC circumC c) (canonicalPoint q k.val)
    (capError (heightError (srcN x) (srcT x))) (1798*localError (heightError (srcN x) (srcT x)))
    geometryBudget hb hcp hrp hdist hp

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.selected_value_base_from_recurrences
