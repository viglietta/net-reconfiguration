import Bridge.EmitStrain
import Bridge.EmitReserve
import ConvexUnfolding.Nets.TheoremT.ExteriorIncidentCertificate
import ConvexUnfolding.Nets.TheoremT.ExteriorRowDecisions

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding ConnectedDevelopment
open SectionI SectionI.Ext SectionI.TheoremT SectionI.Fib SectionI.Fib.FwdA
open SectionJ.Registered SectionJ.TheoremT SectionJ.TheoremT.SourcePhase SectionJ.Development
open SectionH.CountingExterior.ExteriorMesh SectionH.CountingExterior.ExteriorDecode
open SingleCut Chain.Cuts

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 750000
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
open SectionK.ExteriorSAT SectionK.ExteriorGrid SectionC.DyadicBounds

theorem ideal_grid (i : Nat) (hi : i < 1797) (r : Fin 3) :
    Grid latticeDen (corner (ideal i) r) := by
  rw [ideal,nominal_corner_table]
  exact table_corner_grid _ _ _ canonical_footprint i hi r

theorem positive_grid {u v : Point Rat} (hu : Grid latticeDen u) (hv : Grid latticeDen v)
    (h : 0 < det u v) : radius 1854 ≤ det u v := by
  have bound : 1/(latticeDen*latticeDen) ≤ det u v := det_gap lattice_pos hu hv h
  exact Rat.le_trans (by decide +kernel) bound

theorem grid_margin : TripleReserve (Grid latticeDen) (radius 1854) := by
  intro u v w hu hv hw pos
  exact positive_grid (grid_sub hv hu) (grid_sub hw hu) pos

theorem ideal_positive (i : Nat) (hi : i < 1797) :
    Counterclockwise (ideal i) :=
  nominal_layout_positive _ _ _ canonical_footprint CanB.decode_e0 i hi

namespace Scene
variable (z : Scene I reg p q H C A k f mask)

theorem local_bound {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) :
    CornerBounds.Bounds 1797 z.localActual ideal z.localSpeed
      (GuardErrors.t k) (GuardErrors.t k * GuardErrors.t k * z.B) z.B z.B := by
  refine ⟨z.bound.pos,z.bound.err,z.bound.rad,z.bound.vel,?_,?_,?_⟩
  · intro i hi r
    rw [← z.placement fine ready i hi,localRef,localActual,corner_permute,corner_permute]
    exact z.bound.near _ (ExteriorRoute.face_bound reg.join reg.attachment i hi) _
  · intro i hi r
    rw [← z.placement fine ready i hi,localRef,corner_permute]
    exact z.bound.here _ (ExteriorRoute.face_bound reg.join reg.attachment i hi) _
  · intro i hi r
    exact z.bound.speed _ (ExteriorRoute.face_bound reg.join reg.attachment i hi) _

theorem local_apart {i j : Nat} (apart : Drawing.Apart (z.localActual i) (z.localActual j)) :
    Drawing.Apart (z.actual (reg.join.face i)) (z.actual (reg.join.face j)) := by
  obtain ⟨E,o,left,right⟩ := apart
  refine ⟨E,o,?_,?_⟩
  · intro r
    simpa only [localActual,corner_permute,inverse_index] using left ((order reg i).inverse.index r)
  · intro r
    simpa only [localActual,corner_permute,inverse_index] using right ((order reg j).inverse.index r)

end Scene
end
end Bridge.Forward
