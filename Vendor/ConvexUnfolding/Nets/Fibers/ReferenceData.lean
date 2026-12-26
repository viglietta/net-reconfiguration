module

public import ConvexUnfolding.Nets.Labels.ReferenceRecords
public import ConvexUnfolding.Nets.Fibers.FwdB2

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Forward data bound to the actual labelled reference body

The inherited TData2 remains unchanged. This additive Prop retains the raw
reference metrics, hinge sides, actual labelled heights, first-order field,
and the same corner reordering for layout and field. It fixes admissibility
to AdmW 4. It does not assume or assert any separating row or pair coverage.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Fib

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionH.CountingExterior

abbrev RLayout := Nat → Triangle Rat
abbrev RField := Nat → Fin 3 → Point Rat

/-- The raw tree develops the literal reference footprints with opposite hinge sides. -/
def RefTreeGeometry (I : DeterministicTreeChecker.Input)
    (P : Nat → Fin 3 → Point Rat) (L0 : RLayout) : Prop :=
  TreeGlued I.length (DeterministicTreeChecker.parent I)
      (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) L0 ∧
    (∀ i, i < I.length → ∀ k l : Fin 3,
      sq (sub (corner (L0 i) l) (corner (L0 i) k)) = sq (sub (P i l) (P i k))) ∧
    HingeOpposite I.length (DeterministicTreeChecker.parent I)
      (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) L0

/-- Actual labelled reference geometry and field, before independent CCW reorderings. -/
def ReferenceBound (x mask : W) (Lay : RLayout) (V : RField) : Prop :=
  let I := Labels.recordInput x mask
  ∃ (o : SectionD.BinarySourceAssembly.Output) (L0 : RLayout) (U0 : RField),
    Con.reference Ext.coeffHeight x = some o ∧
    RefTreeGeometry I (Labels.recordPoint x o mask) L0 ∧
    FirstOrderField I.length (DeterministicTreeChecker.parent I)
      (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I)
      L0 (Labels.recordHeight x o mask) U0 ∧
    Lay = CP.pX (FwdB2.sgnP L0) L0 ∧ V = CP.pV (FwdB2.sgnP L0) U0

/-- Corollary T data with the actual reference/height/field binding retained. -/
def TDataRef (x mask : W) (X Lay : RLayout) (V : RField) (C Γ : Rat) : Prop :=
  FwdB2.TData2 (Labels.mesh x) mask X Lay V (AdmW 4) C Γ ∧
    ReferenceBound x mask Lay V

/-- The exact parsed/decoded/satisfying prefix used by the forward construction. -/
def DecodedForward (x : W) (src : BinarySource.Source) (e σ β : W) : Prop :=
  BinarySource.parse x = some src ∧ ExteriorDecode.decode (srcN x) e = true ∧
    σ.length = 3*(BinarySource.compileSource src).triples ∧
    SATWeights.choose (BinarySource.compileSource src).weights σ =
      (BinarySource.compileSource src).target ∧
    β.length = (BinarySource.compileSource src).triples

/-- Analytic/reference existence only: no finite row or certificate conclusion is included. -/
def FwdRefSpec (ds dr : W → Rat) : Prop :=
  ∀ x src e σ β, DecodedForward x src e σ β →
    ∃ (X Lay : RLayout) (V : RField) (C Γ : Rat),
      TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ ∧ C < ds x ∧ Γ < dr x

theorem TDataRef.to_data {x mask : W} {X Lay : RLayout} {V : RField} {C Γ : Rat}
    (h : TDataRef x mask X Lay V C Γ) :
    FwdB2.TData2 (Labels.mesh x) mask X Lay V (AdmW 4) C Γ := h.1

/-- Projection is available for consumers that do not need reference provenance. -/
theorem FwdRefSpec.to_inherited {ds dr : W → Rat} (h : FwdRefSpec ds dr) :
    FwdB2.TFwdSpec2 Labels.mesh ds dr := by
  intro x src hp e σ β hd hσ hT hβ
  obtain ⟨X, Lay, V, C, Γ, hD, hC, hΓ⟩ := h x src e σ β ⟨hp, hd, hσ, hT, hβ⟩
  exact ⟨X, Lay, V, AdmW 4, C, Γ, hD.1, hC, hΓ⟩

end ConvexUnfolding.SectionJ.Fib

#print axioms ConvexUnfolding.SectionJ.Fib.FwdRefSpec.to_inherited
