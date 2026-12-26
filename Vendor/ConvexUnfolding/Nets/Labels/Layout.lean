module

public import ConvexUnfolding.Nets.Fibers.FwdCheck
public import ConvexUnfolding.Nets.Validation.RefRows
public import ConvexUnfolding.Nets.Heights.CoeffHeight
public import ConvexUnfolding.Nets.Guards.AcycGuard

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The concrete body's labels, layout, and guard acyclicity

The inherited `Fib.FwdC.realises_con` and `meshValid_con` are specialized using
`Val.theoremV` at the concrete `Ext.coeffHeight`. The exact sorted edge-label
equality and guard acyclicity are exported for downstream consumers.

Every premise concerns a parsed source word or an accepted mask. There is no
remaining layout, validation, or edge-order hypothesis. The stronger star-label
adapter `Fib.RT.LabelId`, the geometric transfer, and the global classifications
are not established by this module.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

/-- The unchanged constructor data at the proved coefficient height. -/
abbrev data : W → BinaryTarget.Data := Con.bodyData Ext.coeffHeight

/-- The unchanged target mesh read from the concrete constructor data. -/
abbrev mesh (x : W) : MaskAdapter.Mesh := meshOf (data x)

theorem body_valid : TheoremVSpec data :=
  Val.theoremV Ext.coeffHeight Ext.coeffHeight_pos

/-- The inherited layout theorem, with Theorem V discharged. -/
theorem realises_layout (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) :
    CanB.RealisesLayout (mesh x) (srcN x) (layoutOf x) :=
  Fib.FwdC.realises_con Ext.coeffHeight body_valid x src hx

/-- The inherited mesh-validity theorem, with Theorem V discharged. -/
theorem mesh_valid (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) : MaskAdapter.MeshValid (mesh x) :=
  Fib.FwdC.meshValid_con Ext.coeffHeight body_valid x src hx

theorem mesh_from_data (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) :
    BinaryTarget.meshFromData (data x) = some (mesh x) := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (body_valid x src hx).2.1
  show BinaryTarget.meshFromData (data x) = some (meshOf (data x))
  unfold meshOf
  rw [hm]
  rfl

/-- The actual facet labels realize the full reference-face list. -/
theorem faces_realise (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) :
    CanB.FacesRealise (BinaryTarget.faceLabels (data x)) (srcN x) := by
  obtain ⟨hhull, _, _, _⟩ := HullEdgeIncidence.meshFromData_decomposition
    (data x) (mesh x) (mesh_from_data x src hx)
  exact CanB.facesRealise_of_perm _ _
    (HullFacetUniqueness.hullFacets_nodup _ _ hhull)
    (CanB.faceLabels_bodyData_perm Ext.coeffHeight x src hx)

/-- The exact sorted edge positions used by `Kmask` are the target's edge labels. -/
theorem edge_labels (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) :
    BinaryTarget.edgeLabels (BinaryTarget.faceLabels (data x)) = fullLabels (srcN x) := by
  have hN : 1 ≤ srcN x := by
    rw [srcN_of_parse hx]
    exact ExteriorCount.nSrc_pos x src hx
  exact CanB.edgeLabels_eq (data x) (mesh x) (mesh_from_data x src hx)
    (srcN x) hN (faces_realise x src hx)

/-- Every accepted mask on the concrete body has acyclic retained guard hinges. -/
theorem guard_acyclic (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (mask : W)
    (hc : MaskAdapter.check (mesh x) mask = true) (j : Nat) :
    H1Cert.GuardAcyclic (srcN x) mask j :=
  H1Cert.Acyc.guardAcyclic_of_check (realises_layout x src hx) hc j

end
end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.body_valid
#print axioms ConvexUnfolding.SectionJ.Labels.realises_layout
#print axioms ConvexUnfolding.SectionJ.Labels.mesh_valid
#print axioms ConvexUnfolding.SectionJ.Labels.mesh_from_data
#print axioms ConvexUnfolding.SectionJ.Labels.faces_realise
#print axioms ConvexUnfolding.SectionJ.Labels.edge_labels
#print axioms ConvexUnfolding.SectionJ.Labels.guard_acyclic
