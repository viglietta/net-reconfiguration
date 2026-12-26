module

public import ConvexUnfolding.Nets.Labels.Layout
public import ConvexUnfolding.Nets.Validation.LinkCycles
public import ConvexUnfolding.Nets.Labels.ReferencePoints

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Cyclic links at every vertex of the unchanged forward body
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.PhysicalLinks

open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface

theorem all (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (a : Nat) (ha : a<(points (Labels.data x)).length) :
    ∃cyc, Val.LinkCycle (faceLabels (Labels.data x)) a cyc := by
  obtain ⟨o,hr,_⟩ := Con.reference_spec Ext.coeffHeight x src hx
  have hsize := (Con.physicalBody_spec Ext.coeffHeight x src hx o hr).2.2.1
  have hlen : (points (Labels.data x)).length=901+srcN x := by
    simpa only [Labels.data,Con.bodyData,points,PhysicalBody.data,List.length_map] using hsize
  rw [hlen] at ha
  apply Val.link_cycles (srcN x) (Val.srcN_pos x src hx) _ _ a ha
  change (faceLabels (Con.physicalBody Ext.coeffHeight x).data).Perm _
  rw [CanB.faceLabels_data]
  exact Val.faces_perm Ext.coeffHeight x src hx

end ConvexUnfolding.SectionJ.PhysicalLinks

#print axioms ConvexUnfolding.SectionJ.PhysicalLinks.all
