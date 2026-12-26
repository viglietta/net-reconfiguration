module

public import ConvexUnfolding.Nets.Labels.RecordLabels

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Valid actual checker records for every decoded forward input

The inherited forward-mask spanning-tree theorem and the concrete layout
contract give route validity. Mesh validity then gives the actual checker
input predicate and exact record count. These implications require only a
parsed source, decoded exterior, satisfying source assignment, and routing
bits of the specified length; no nonoverlap or mask acceptance is assumed.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.MaskAdapter

noncomputable section

/-- The actual forward traversal is valid before any geometric acceptance conclusion. -/
theorem forward_route (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (e σ β : W) (hd : ExteriorDecode.decode (srcN x) e = true)
    (hσl : σ.length = 3*(BinarySource.compileSource src).triples)
    (hσT : SATWeights.choose (BinarySource.compileSource src).weights σ = (BinarySource.compileSource src).target)
    (hβ : β.length = (BinarySource.compileSource src).triples) :
    RouteValid (mesh x) (FwdC.fwd (mesh x) x e σ β)
      (traversal (mesh x) (FwdC.fwd (mesh x) x e σ β)) := by
  have hft := FwdC.forward_fullTree Ext.coeffHeight body_valid x src hx e σ β hd hσl hσT hβ
  have hL : LabelPartition (layoutOf x).nE (layoutOf x).nX (3*srcN x)
      (layoutOf x).extPos (layoutOf x).srcPos (layoutOf x).posLabel :=
    ExteriorMesh.label_partition (srcN x)
  have hcheck := (CanB.checkRoute_iff_fullTree (mesh x) (srcN x) (layoutOf x)
    (mesh_valid x src hx) hL (realises_layout x src hx) _
    (FwdC.fwd_length Ext.coeffHeight x e σ β)).mpr hft
  exact (checkRoute_correct _ _ _).mp hcheck

/-- The S6 input records satisfy the unchanged deterministic checker's input predicate. -/
theorem forward_input_valid (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (e σ β : W)
    (hd : ExteriorDecode.decode (srcN x) e = true)
    (hσl : σ.length = 3*(BinarySource.compileSource src).triples)
    (hσT : SATWeights.choose (BinarySource.compileSource src).weights σ = (BinarySource.compileSource src).target)
    (hβ : β.length = (BinarySource.compileSource src).triples) :
    DeterministicTreeChecker.InputValid (recordInput x (FwdC.fwd (mesh x) x e σ β)) :=
  record_input_valid x src hx _ (forward_route x src hx e σ β hd hσl hσT hβ)

theorem forward_record_count (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (e σ β : W)
    (hd : ExteriorDecode.decode (srcN x) e = true)
    (hσl : σ.length = 3*(BinarySource.compileSource src).triples)
    (hσT : SATWeights.choose (BinarySource.compileSource src).weights σ = (BinarySource.compileSource src).target)
    (hβ : β.length = (BinarySource.compileSource src).triples) :
    (recordInput x (FwdC.fwd (mesh x) x e σ β)).length = 1798 + 2*srcN x :=
  record_count x src hx _ (forward_route x src hx e σ β hd hσl hσT hβ)

end
end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.forward_route
#print axioms ConvexUnfolding.SectionJ.Labels.forward_input_valid
#print axioms ConvexUnfolding.SectionJ.Labels.forward_record_count
