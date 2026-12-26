import Bridge.EmitFixedError
import Bridge.EmitStrain
import ConvexUnfolding.Nets.Canonical.NominalStability
import ConvexUnfolding.Nets.Tables.CanonicalSlotCertificate
import ConvexUnfolding.Nets.Canonical.ContactAxes

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward
open ConvexUnfolding SectionI SectionI.Ext SectionI.PropW
open SectionJ SectionJ.Canonical SectionJ.Canonical.Perturb SectionJ.Registered
open SectionC.DyadicBounds SectionH.FixedSupport SectionH.FixedSupport.Cert
open SingleCut Chain.Cuts
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

structure Perturbed (Y t : Nat → Rat) (d : Rat) : Prop where
  low : 0 ≤ d
  small : d ≤ 1
  corner : ∀ q, q < 1797 → ∀ k : Fin 3,
    let v := Labels.labelAt (lface (layoutOf CanB.footP 1 CanB.e0) q) k
    (lH Y 1 (layoutOf CanB.footP 1 CanB.e0) v).abs ≤ 4 ∧
    (lH Y 1 (layoutOf CanB.footP 1 CanB.e0) v -
      lH (baseHeight 1 t) 1 (layoutOf CanB.footP 1 CanB.e0) v).abs ≤ d

variable {Y t : Nat → Rat} {d : Rat}

theorem modified_cap_error (h : Perturbed Y t d) (q : Nat) (hq : q<1797) (hgeom : geometryCheck q=true)
    (p : Q2) (hp : n1 p≤geometryBudget) :
    n1 (sub2 (capS CanB.footP Y 1 (layoutOf CanB.footP 1 CanB.e0) q p)
      (capS CanB.footP (baseHeight 1 t) 1 (layoutOf CanB.footP 1 CanB.e0) q p))≤
        capError d := by
  have hsmall := h.small
  apply canonical_cap_lip _ _ q hgeom _ _ p hp
  intro k
  have hh := h.corner q hq k
  dsimp only at hh ⊢
  generalize lH Y 1 (layoutOf CanB.footP 1 CanB.e0)
    (Labels.labelAt (lface (layoutOf CanB.footP 1 CanB.e0) q) k)=a at hh ⊢
  generalize lH (baseHeight 1 t) 1 (layoutOf CanB.footP 1 CanB.e0)
    (Labels.labelAt (lface (layoutOf CanB.footP 1 CanB.e0) q) k)=b at hh ⊢
  refine ⟨by have := hh.1; grind,?_,hh.2⟩
  have hb : b=a-(a-b) := by grind
  rw [hb]
  have ha := abs_sub_le a (a-b)
  grind

theorem modified_local_error (h : Perturbed Y t d)
    (hgeom : ∀ q, q<1797 → geometryCheck q=true)
    (f : Nat) (gab : Nat × Nat × Nat)
    (hm : gab∈adjOf (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) f) :
    coefficientDistance
      (newField (capS CanB.footP Y 1 (layoutOf CanB.footP 1 CanB.e0) f)
        (capS CanB.footP Y 1 (layoutOf CanB.footP 1 CanB.e0))
        (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)) gab)
      (newField (capS CanB.footP (baseHeight 1 t) 1 (layoutOf CanB.footP 1 CanB.e0) f)
        (capS CanB.footP (baseHeight 1 t) 1 (layoutOf CanB.footP 1 CanB.e0))
        (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)) gab)≤
      localError d := by
  have hfg := adjOf_both_lt _ (selectedHinges_faces 1 CanB.e0 _) f gab hm
  obtain ⟨i,j,hi,hj,_,ha,hb⟩ := canonical_adj_corners f gab hm
  have hpa := geometryCheck_point f (hgeom f hfg.1) i hi
  have hpb := geometryCheck_point f (hgeom f hfg.1) j hj
  have hed := geometryCheck_edge f (hgeom f hfg.1) i j hi hj
  unfold canonicalEdge at hed
  rw [ha,hb] at hed
  rw [ha] at hpa
  rw [hb] at hpb
  have he := capError_nonneg _ h.low
  have hB : 0≤geometryBudget := by have := geometryBudget_one; grind
  exact newField_cap_bound _ _ f _ gab _ geometryBudget geometryBudget he hB hB
    (modified_cap_error h f hfg.1 (hgeom f hfg.1) _ hpa)
    (modified_cap_error h f hfg.1 (hgeom f hfg.1) _ hpb)
    (modified_cap_error h gab.1 hfg.2 (hgeom gab.1 hfg.2) _ hpa)
    (modified_cap_error h gab.1 hfg.2 (hgeom gab.1 hfg.2) _ hed.1)
    hpa hed.1 hed.2

theorem modified_propagate_from_recurrences
    (F : Nat → Nat → Rat × Q2)
    (hroot : ∀ c, c<3 → ∀ s, s<9 → F s (canonicalRoot c)=(0,(0,0)))
    (hrec : ∀ f gab, gab∈adjOf (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) f →
      ∀ s, s<9 → newField (slotValue (canonicalCapSlot s) (F s) f) (canonicalCapSlot s)
        (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)) gab=F s gab.1)
    (h : Perturbed Y t d)
    (hgeom : ∀ q, q<1797 → geometryCheck q=true)
    (c : Nat) (hc : c<3) (q : Nat) (v : Rat × Q2)
    (hv : (propagate CanB.footP Y 1 (layoutOf CanB.footP 1 CanB.e0)
      (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) (canonicalRoot c)).getD q none=some v) :
    coefficientDistance v (weightedField F t q)≤
      1798*localError d := by
  apply propagate_within CanB.footP Y (baseHeight 1 t) 1
    (layoutOf CanB.footP 1 CanB.e0) (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0))
    (weightedField F t) _
    (localError_nonneg _ h.low)
    (selectedHinges_faces 1 CanB.e0 _) _ canonical_adj_edge_ne
    (modified_local_error h hgeom) (canonicalRoot c) (canonicalRoot_lt c hc)
    (weightedField_zero F t (canonicalRoot c)
      (hroot c hc)) q v hv
  intro f gab hm
  have hb := adjOf_both_lt _ (selectedHinges_faces 1 CanB.e0 _) f gab hm
  exact canonical_weighted_recurrence F t f gab hb.1 hb.2
    (hrec f gab hm)

theorem modified_value_base_from_recurrences
    (F : Nat → Nat → Rat × Q2)
    (hroot : ∀ c, c<3 → ∀ s, s<9 → F s (canonicalRoot c)=(0,(0,0)))
    (hrec : ∀ f gab, gab∈adjOf (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) f →
      ∀ s, s<9 → newField (slotValue (canonicalCapSlot s) (F s) f) (canonicalCapSlot s)
        (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)) gab=F s gab.1)
    (h : Perturbed Y t d)
    (hgeom : ∀ q, q<1797 → geometryCheck q=true)
    (q : Nat) (hq : q<1797) (k : Fin 3) :
    n1 (sub2 (CanB.valueOf CanB.footP Y nuC circumC 1 CanB.e0 q k.val)
      (CanB.valueOf CanB.footP (baseHeight 1 t) nuC circumC 1 CanB.e0 q k.val))≤
        valueError d := by
  let c := canonicalComponent q
  let FF := weightedField F t
  have hc : c<3 := canonicalComponent_lt q
  have hs := (canonical_propagate_isSome_iff CanB.footP Y 1
    (layoutOf CanB.footP 1 CanB.e0) c hc q hq).mpr rfl
  obtain ⟨ff,hff⟩ := Option.isSome_iff_exists.mp hs
  have hdist := modified_propagate_from_recurrences F hroot hrec h hgeom c hc q ff hff
  have hfield := canonical_fieldOf_propagated Y q hq ff hff
  have hbase := canonical_fieldOf_slots F t nuC circumC
    hroot hrec q hq
  unfold CanB.valueOf
  rw [hfield,hbase]
  simp only [Option.getD_some]
  rw [triList_getD_labelAt _ k,←canonicalPoint_actual q k]
  have hp := geometryCheck_point q (hgeom q hq) k.val k.isLt
  have hcp := modified_cap_error h q hq (hgeom q hq) (canonicalPoint q k.val) hp
  have hrp := modified_cap_error h (canonicalRoot c) (canonicalRoot_lt c hc)
    (hgeom (canonicalRoot c) (canonicalRoot_lt c hc)) (CanB.footP c) (port_point_bound c hc)
  have hb : 0≤geometryBudget := by have := geometryBudget_one; grind
  exact correctedValue_lip _ _ _ _ ff (FF q) (canonicalPhase nuC circumC c) (canonicalPoint q k.val)
    (capError d) (1798*localError d)
    geometryBudget hb hcp hrp hdist hp

end
end Bridge.Forward
