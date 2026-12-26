module

public import ConvexUnfolding.Nets.Tables.H1ActualCurvature
public import ConvexUnfolding.Nets.Tables.H1FiredMargin

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

All rows for one actual guard use the same curvatures, including the selected
profile on an active guard. The score uses integer projection units and the
archived template cycle order.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W srcN)
open ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

theorem h1_actual_fired_rows (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : Output) (ho : Con.reference H x=some o)
    (j : Nat) (hj : j < 13) :
    let label := fun w => sourceShift (srcN x) (guardVertex (guardSpec j) w)
    let r := (h1GuardSign j : Rat)*h1GuardRho j (inputParameters x)
    let m := h1GramAt j
    let bound : Rat := ((-(m.den*2^925) : Int) : Rat)
    ∃ K : Nat → Rat,
      (∀ z, 3≤z → z<71 → starCurv (fun w => refP o (label w)) (h1Star z) (fun w => refH o (label w)) =
        (det2 (h1GuardU j) (h1GuardV j))⁻¹*(r*r*K z)) ∧
      (∀ par t, t ∈ edgeTags → EdgeFires par t →
        h1SelectedRow K m t.1 t.2.1 1 (Anc par t.1) < bound) ∧
      (∀ par t, t ∈ hubTags → HubFires par t →
        let sign : Int := if t.1 == 1 then -1 else 1
        h1SelectedRow K m 3 4 sign (Sec par t.1) < bound ∧
        h1SelectedRow K m 3 14 sign (Sec par t.1) < bound) := by
  classical
  intro label r m bound
  let K := fun z => if hz : 3≤z ∧ z<71 then
    (h1_actual_guard_curvature H x src hx o ho j z hj hz.1 hz.2).choose else 0
  have hk (z : Nat) (hl : 3≤z) (hu : z<71) :
      h1CurvLower z ≤ K z ∧ K z ≤ h1CurvUpper z ∧
      starCurv (fun w => refP o (label w)) (h1Star z) (fun w => refH o (label w)) =
        (det2 (h1GuardU j) (h1GuardV j))⁻¹*(r*r*K z) := by
    simpa only [K, dif_pos (And.intro hl hu)] using
      (h1_actual_guard_curvature H x src hx o ho j z hj hl hu).choose_spec
  have hbound (z : Nat) (hl : 3≤z) (hu : z<71) :=
    And.intro (hk z hl hu).1 (hk z hl hu).2.1
  exact ⟨K, fun z hl hu => (hk z hl hu).2.2, fun par t ht hf =>
    h1_fired_edge_margin K hbound j hj par t ht hf, fun par t ht hf =>
    h1_fired_hub_margins K hbound j hj par t ht hf⟩

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_actual_fired_rows
