import Bridge.EmitPointPay
import ConvexUnfolding.Nets.TheoremT.ExteriorEdgeDirection
import ConvexUnfolding.Nets.TheoremT.ExteriorEdgeCertificate
import ConvexUnfolding.Nets.TheoremT.ExteriorClassifierDisjoint
import ConvexUnfolding.Nets.TheoremT.ExteriorStrictCertificate

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Ext SectionI.PropW SectionI.TheoremT
open SectionI.Fib.FwdK SectionI.Fib.FwdB SectionI.Fib.H2W
open SectionJ.TheoremT.SourcePhase SectionK.ExteriorSAT SectionK.ExteriorGrid
open SectionK.ExteriorOverlap SectionC.DyadicBounds SingleCut
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 14000

variable {U : Nat → Fin 3 → Q2} {d : Rat} {i j : Nat} {R : List Row}

section
variable {ideal : Nat → Triangle Rat}
    (ideal_positive : ∀ i, i < 1797 → Counterclockwise (ideal i))
    (ideal_grid : ∀ i, i < 1797 → ∀ r, Grid latticeDen (corner (ideal i) r))
include ideal_positive ideal_grid
theorem edge_paid (hi : i < 1797) (hj : j < 1797)
    (cl : classifyPair (corners3 (ideal i)) (corners3 (ideal j)) = .edge R)
    (ok : Accepted d (value U i j) (.edge R)) : Paid ideal U d i j := by
  obtain ⟨p,r,e,ne,hp,hq,hr,ht,axis,par,rows⟩ := edge_contact_shape _ _ _ cl
  have cc := ideal_positive i hi
  have dd := ideal_positive j hj
  obtain ⟨sg,hsg,eq⟩ := full_axis_direction _ _ cc dd p r e ⟨hp,hq⟩ ⟨hr,ht⟩ ne axis par
  have dir := (supports_dir_iff _ _ e).mpr (axis_support _ _ cc dd e axis).2
  have hkl : pick (ideal j) p ≠ pick (ideal j) r := by
    intro same
    apply ne
    rw [←location _ _ hq,←location _ _ ht,same]
  have pay (z : Q2) (hz : z=p ∨ z=r) :
      d ≤ sg*det (sub r p) (sub (U j (pick (ideal j) z)) (U i (pick (ideal i) z))) := by
    let v : Row := ((corners3 (ideal i)).idxOf z,(corners3 (ideal j)).idxOf z,e)
    have hv : v ∈ R := by rw [rows]; rcases hz with rfl|rfl <;> simp [v]
    have h : d ≤ det2 e (sub2 (U j (pick (ideal j) z)) (U i (pick (ideal i) z))) := ok v hv
    rw [eq] at h
    unfold det2 scale2 sub2 at h
    unfold det sub
    grind only
  apply full_edge_certificate ideal U (AdmW 4) (radius 1854) d _ grid_margin admissible i j
    (pick _ p) (pick _ r) (pick _ p) (pick _ r) hkl
    ((location _ _ hq).trans (location _ _ hp).symm)
    ((location _ _ ht).trans (location _ _ hr).symm) dd sg hsg
  · intro h hh k
    rcases hh with rfl|rfl
    · exact ideal_grid _ hi k
    · exact ideal_grid _ hj k
  · intro u
    have h := dir _ (unit_corner_mem _ u) p hq
    rw [location _ _ hp,location _ _ hr]
    rw [eq] at h
    unfold det2 scale2 sub2 at h
    unfold orient
    grind only
  · intro u
    have h := dir p hp _ (unit_corner_mem _ u)
    rw [location _ _ hp,location _ _ hr]
    rw [eq] at h
    unfold det2 scale2 sub2 at h
    unfold orient
    grind only
  · rw [location _ _ hp,location _ _ hr]
    exact pay p (.inl rfl)
  · rw [location _ _ hp,location _ _ hr]
    exact pay r (.inr rfl)

theorem disjoint_paid (hi : i < 1797) (hj : j < 1797)
    (cl : classifyPair (corners3 (ideal i)) (corners3 (ideal j)) = .disjoint) :
    Paid ideal U d i j ∨ Paid ideal U d j i := by
  apply closed_disjoint_cert ideal U (AdmW 4) (radius 1854) d _ grid_margin admissible i j
    _ (ideal_positive _ hi) (ideal_positive _ hj) (classifier_disjoint_closed _ _ cl)
  intro h hh w hw
  obtain ⟨u,rfl⟩ := unitAt_surj _ hw
  rw [unitAt_carry]
  rcases hh with rfl|rfl
  · exact ideal_grid _ hi u
  · exact ideal_grid _ hj u

end

theorem cross_paid (h : Margins U d) (pos : 0 < d) (hi : i < 1797) (hj : j < 1797)
    (a : CanB.bList.contains i = false) (b : CanB.bList.contains j = true) :
    Paid ideal U d i j ∨ Paid ideal U d j i := by
  have ok := h.cross pos i j hi a b
  cases cl : classifyPair (corners3 (ideal i)) (corners3 (ideal j)) with
  | disjoint => exact disjoint_paid ideal_positive ideal_grid hi hj cl
  | point R => rw [cl] at ok; exact point_paid ideal_positive ideal_grid hi hj pos cl ok
  | edge R => rw [cl] at ok; exact .inl (edge_paid ideal_positive ideal_grid hi hj cl ok)
  | _ => rw [cl] at ok; exact False.elim ok

end
end Bridge.Forward
