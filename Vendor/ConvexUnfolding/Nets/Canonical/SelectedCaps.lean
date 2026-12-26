module

public import ConvexUnfolding.Nets.Canonical.PerturbCaps
public import ConvexUnfolding.Nets.Canonical.ReliefScale

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Cap-strain and local-update bounds for actual selected heights

The reference output is held fixed. Its proved corner-height remainder
feeds the generic gradient and strain estimates on the canonical layout.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem selected_cap_error (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o) (q : Nat) (hq : q<1797) (hgeom : geometryCheck q=true)
    (p : Q2) (hp : n1 p≤geometryBudget) :
    n1 (sub2 (capS CanB.footP (selectedHeight x o) 1 (layoutOf CanB.footP 1 CanB.e0) q p)
      (capS CanB.footP (baseHeight 1 (inputParameters x)) 1 (layoutOf CanB.footP 1 CanB.e0) q p))≤
        capError (heightError (srcN x) (srcT x)) := by
  have hT : 1≤srcT x := by
    rw [Interface.srcT_of_parse hx]
    exact ReliefSelection.sourceT_pos src hx
  have hsmall := (heightError_bounds (srcN x) (srcT x) hT).2.1
  apply canonical_cap_lip _ _ q hgeom _ _ p hp
  intro k
  have hh := selected_height_corner H x src hx o ho q hq k
  dsimp only at hh ⊢
  generalize lH (selectedHeight x o) 1 (layoutOf CanB.footP 1 CanB.e0)
    (Labels.labelAt (lface (layoutOf CanB.footP 1 CanB.e0) q) k)=a at hh ⊢
  generalize lH (baseHeight 1 (inputParameters x)) 1 (layoutOf CanB.footP 1 CanB.e0)
    (Labels.labelAt (lface (layoutOf CanB.footP 1 CanB.e0) q) k)=b at hh ⊢
  refine ⟨by have := hh.1; grind,?_,hh.2⟩
  have hb : b=a-(a-b) := by grind
  rw [hb]
  have ha := abs_sub_le a (a-b)
  grind

theorem selected_local_error (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o)
    (hgeom : ∀ q, q<1797 → geometryCheck q=true)
    (f : Nat) (gab : Nat × Nat × Nat)
    (hm : gab∈adjOf (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) f) :
    coefficientDistance
      (newField (capS CanB.footP (selectedHeight x o) 1 (layoutOf CanB.footP 1 CanB.e0) f)
        (capS CanB.footP (selectedHeight x o) 1 (layoutOf CanB.footP 1 CanB.e0))
        (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)) gab)
      (newField (capS CanB.footP (baseHeight 1 (inputParameters x)) 1 (layoutOf CanB.footP 1 CanB.e0) f)
        (capS CanB.footP (baseHeight 1 (inputParameters x)) 1 (layoutOf CanB.footP 1 CanB.e0))
        (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)) gab)≤
      localError (heightError (srcN x) (srcT x)) := by
  have hfg := adjOf_both_lt _ (selectedHinges_faces 1 CanB.e0 _) f gab hm
  obtain ⟨i,j,hi,hj,_,ha,hb⟩ := canonical_adj_corners f gab hm
  have hpa := geometryCheck_point f (hgeom f hfg.1) i hi
  have hpb := geometryCheck_point f (hgeom f hfg.1) j hj
  have hed := geometryCheck_edge f (hgeom f hfg.1) i j hi hj
  unfold canonicalEdge at hed
  rw [ha,hb] at hed
  rw [ha] at hpa
  rw [hb] at hpb
  have hT : 1≤srcT x := by
    rw [Interface.srcT_of_parse hx]
    exact ReliefSelection.sourceT_pos src hx
  have he := capError_nonneg _ (heightError_bounds (srcN x) (srcT x) hT).1
  have hB : 0≤geometryBudget := by have := geometryBudget_one; grind
  exact newField_cap_bound _ _ f _ gab _ geometryBudget geometryBudget he hB hB
    (selected_cap_error H x src hx o ho f hfg.1 (hgeom f hfg.1) _ hpa)
    (selected_cap_error H x src hx o ho f hfg.1 (hgeom f hfg.1) _ hpb)
    (selected_cap_error H x src hx o ho gab.1 hfg.2 (hgeom gab.1 hfg.2) _ hpa)
    (selected_cap_error H x src hx o ho gab.1 hfg.2 (hgeom gab.1 hfg.2) _ hed.1)
    hpa hed.1 hed.2

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.selected_cap_error
#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.selected_local_error
