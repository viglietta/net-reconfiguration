module

public import ConvexUnfolding.Nets.Tables.CanonicalSlotMeaning
public import ConvexUnfolding.Nets.Canonical.LayoutCodeData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Canonical hinge labels use the proved finite layout metadata

Only natural-number face/vertex metadata is exposed for local checks. The
canonical points and the actual field are not evaluated in this module.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind

def canonicalHingeLab (x : Nat) : Nat × Nat :=
  if 561≤(I0 x).1 ∧ 561≤(I0 x).2 then
    edgeOf (X1H.mpf (Canonical.codeS6.2.2.getD
      (partIdx (CanB.lowPrs.map (·.1)) (I0 x).1) []) (X1H.lab 1 x).1)
      (X1H.mpf (Canonical.codeS6.2.2.getD
      (partIdx (CanB.lowPrs.map (·.1)) (I0 x).1) []) (X1H.lab 1 x).2)
  else X1H.lab 1 x

theorem canonicalHingeLab_actual (P : Nat → Q2) (x : Nat) :
    X1H.hingeLab 1 CanB.e0 (layoutOf P 1 CanB.e0) x=canonicalHingeLab x := by
  rw [CanB.layoutOf_eqV Canonical.verts_ok P,Canonical.layoutV_code,
    Canonical.layoutCodes_table]
  unfold X1H.hingeLab canonicalHingeLab
  rw [CanB.lowerParts_e0]
  rfl

theorem canonicalFace_actual (P : Nat → Q2) (q : Nat) (hq : q<1797) :
    lface (layoutOf P 1 CanB.e0) q=Canonical.codeFace q := by
  rw [CanB.layoutOf_eqV Canonical.verts_ok P]
  exact Canonical.actual_code_face P q hq

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.canonicalHingeLab_actual
#print axioms ConvexUnfolding.SectionJ.Registered.canonicalFace_actual
