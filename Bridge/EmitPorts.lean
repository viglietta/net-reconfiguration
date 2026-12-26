import Bridge.EmitDrawFrame
import Bridge.ChainUpper
import ConvexUnfolding.Nets.TheoremT.ExteriorSideGap

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionJ.Registered
open SectionJ.TheoremT SectionJ.TheoremT.SourcePhase SectionK.ExteriorGrid
open SectionH.CountingExterior.ExteriorMesh SectionH.CountingExterior.ExteriorDecode
open SingleCut Chain Chain.Cuts

noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 700000
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    {p q H C A k f : Nat} {mask : List Bool}

abbrev ideal := nominalLayout CanB.footP 1 CanB.e0

def order (i : Nat) : Order :=
  if h : i < 1797 then (GuardOrder.external reg i h).choose else .abc

theorem order_label (i : Nat) (hi : i < 1797) (r : Fin 3) :
    GuardOrder.label D (reg.join.face i) ((order reg i).index r) =
      fixed I.problem (SectionJ.Labels.labelAt (F0 i) r) := by
  rw [order,dite_eq_left hi]
  exact (GuardOrder.external reg i hi).choose_spec r

def Canonical (mask : List Bool) : Prop :=
  ∀ i, i < 2697 → mask.getD (reg.join.edge i) false = CanB.e0.getD i false

theorem canonical (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)) :
    Canonical reg (hinges I reg a j) := by
  intro i hi
  exact (RowRoute.fixed (frameOf reg) _ I rfl a j (ExteriorRoute.outer reg.join i hi)).trans
    (ExteriorRoute.read reg.join CanB.e0 i hi)

variable {reg}
namespace Scene
variable (z : Scene I reg p q H C A k f mask)

def localRef (i : Nat) := permute (order reg i) (z.reference (reg.join.face i))
def localActual (i : Nat) := permute (order reg i) (z.actual (reg.join.face i))
def localSpeed (i : Nat) (r : Fin 3) := z.speed (reg.join.face i) ((order reg i).index r)

theorem intrinsic (i : Nat) (hi : i < 1797) (l r : Fin 3) :
    sq (sub (corner (z.localRef i) r) (corner (z.localRef i) l)) =
      sq (sub (corner (ideal i) r) (corner (ideal i) l)) := by
  have m := ExteriorRoute.face_bound reg.join reg.attachment i hi
  rw [ideal,nominal_corner_table,nominal_corner_table,
    table_corner_metric _ _ _ canonical_footprint i hi r l,
    literal_corner _ _ canonical_footprint i hi r,literal_corner _ _ canonical_footprint i hi l]
  have at_point (k : Fin 3) :
      Holonomy.pos (GuardReady.chart I p q H)
        (GuardOrder.label D (reg.join.face i) ((order reg i).index k)) =
        Ext.fpPt (SectionJ.Labels.labelAt (F0 i) k) := by
    rw [order_label _ _ hi,GuardReady.chart,fixed_xy]
    rfl
  rw [← at_point,← at_point,← GuardTree.name reg.mesh z.route _ m,
    ← GuardTree.name reg.mesh z.route _ m]
  simp only [localRef,reference,originalLayout,corner_permute]
  exact z.frame.reference.2.1 _ (GuardTree.limit z.route _ m) _ _

theorem port {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) (c : Nat) (hc : c < 3) :
    z.localRef (bridgeFace c) = ideal (bridgeFace c) := by
  have kept : mask.getD (reg.join.edge (portIdx c)) false = true :=
    (ready (portIdx c) (E0_port c hc).2).trans
      (decoded_port_bit 1 (by decide) CanB.e0 CanB.decode_e0 c hc)
  have at_root := upper_seed reg z.route fine z.frame hc kept
  have hu : bridgeFace c < 561 := port_faces_upper c hc
  have hi : bridgeFace c < 1797 := by omega
  have eq (r : Fin 3) : corner (z.localRef (bridgeFace c)) r = corner (ideal (bridgeFace c)) r := by
    rw [localRef,corner_permute,ideal,upper_nominal_corner _ _ _ _ hu r,
      literal_corner _ _ canonical_footprint _ hi r]
    exact (at_root _).trans ((congrArg (Holonomy.pos (GuardReady.chart I p q H))
      (order_label reg _ hi r)).trans (fixed_xy I.problem p q _ _))
  exact SectionJ.Development.triangle_eq_of_hinge_corners _ _ 0 1 (by decide)
    (eq 0) (eq 1) (eq 2)

end Scene
end
end Bridge.Forward
