import Bridge.MixedReduction

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

open CanonicalTreeUnfolding ConnectedDevelopment
open ColumnFaces GuardErrors SectionH.CountingExterior.ExteriorDecode

def portFor (a : Nat) := if a = 0 then 2 else if a = 1 then 1 else 0

theorem cap_list (fs : List Bool) {a : Nat} (ha : a=0 ∨ a=1 ∨ a=4) : cap fs a ∈ faces fs := by
  rcases ha with rfl|rfl|rfl
  · simp [cap,faces]
  · simp [cap,faces]
  · exact last fs

variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

theorem anchor_adj (ready : Canonical reg mask) {a : Nat} (ha : a=0 ∨ a=1 ∨ a=4) :
    Adjacent M mask (faceNo D (cap (Sequence.flags I.problem) a))
      (reg.join.face (bridgeFace (portFor a))) := by
  let c := portFor a
  have hc : c < 3 := by unfold c portFor; split <;> first | decide | split <;> decide
  have hz := (E0_port c hc).2
  obtain ⟨limit,touch,_⟩ := inc_spec _ hz
  have bit := (ready (portIdx c) hz).trans
    (decoded_port_bit 1 (by decide) CanB.e0 CanB.decode_e0 c hc)
  let x := cap (Sequence.flags I.problem) a
  have swap : HullRows.side (RegisteredPatch.fixed (Sequence.flags I.problem) id)
      (E0 (portIdx c)) = HullRows.side id (E0 (portIdx c)) := by
    rw [(E0_port c hc).1]
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with h|h|h <;> rw [h] <;> rfl
  have ends : onFace x (E0 (portIdx c)).1 ∧ onFace x (E0 (portIdx c)).2 := by
    rw [(E0_port c hc).1]
    unfold x c
    rcases ha with rfl|rfl|rfl <;> simp [cap,portFor,portEdge,onFace,Bridge.Column.corner]
  have side : HullRows.carries (HullRows.stamp id x)
      (HullRows.side (RegisteredPatch.fixed (Sequence.flags I.problem) id) (E0 (portIdx c))) := by
    rw [swap]
    exact HullRows.sorted reg.inj (RegisteredPatch.ordered _ hz) ends.1 ends.2
  have mem := (face_iff _ _).mp (cap_list (Sequence.flags I.problem) ha)
  have meet := HullRows.pair reg.mesh (reg.labelled mem) (reg.external _ limit)
    (reg.separated mem limit) side (reg.carries_edge hz touch)
  exact edge_adj reg hz bit meet

theorem chain_dist (x y w : Point Rat) :
    n1 (sub x w) ≤ n1 (sub x y) + n1 (sub y w) := by
  have e : sub x w = add (sub x y) (sub y w) := by
    apply Prod.ext <;> simp only [sub,add] <;> grind only
  rw [e]
  exact n1_add_le _ _

theorem actual_near (fbig : 1200 ≤ f) {i : Nat} (hi : i < M.faces.length) (r : Fin 3) :
    n1 (sub (corner (z.actual i) r) (corner (z.reference i) r)) ≤ radius 1950 := by
  let x := sub (corner (z.actual i) r) (corner (z.reference i) r)
  let v := z.speed i r
  have l : n1 (sub x (smul (t k) v)) ≤ t k*t k*z.B := z.bound.near i hi r
  have h := n1_smul_le (t k) v
  have y : 0 < t k := z.bound.pos
  rw [Rat.abs_of_nonneg (Rat.le_of_lt y)] at h
  have mul := Rat.mul_le_mul_of_nonneg_left (z.bound.speed i hi r) (Rat.le_of_lt y)
  have e : x = add (sub x (smul (t k) v)) (smul (t k) v) := by
    apply Prod.ext <;> simp only [add,sub] <;> grind only
  have near : n1 x ≤ n1 (sub x (smul (t k) v)) + n1 (smul (t k) v) :=
    by conv => lhs; rw [e]
       exact n1_add_le _ _
  have tb := Rat.mul_nonneg (Rat.le_of_lt y) z.bound.rad
  have := Rat.mul_le_mul_of_nonneg_right z.small tb
  have := Rat.mul_le_mul_of_nonneg_right z.one tb
  have lim := z.reserve 1950 (by unfold fractionBits; omega)
  change t k * n1 v ≤ t k * z.B at mul
  unfold CornerBounds.loss at lim
  change n1 x ≤ _
  grind only

theorem bound_at {L : Nat} (fine : Chain.Precision I.problem p q L)
    (qbig : 2000 ≤ q) (fbig : 1200 ≤ f) {u : Face} (hu : listed I u) (r : Fin 3) :
    n1 (sub (corner (z.actual (faceNo D u)) r)
      (limit (GuardOrder.label D (faceNo D u) r))) ≤ radius 1900 := by
  have hit : faceNo D u ∈ reg.join.patch.faces := List.mem_map.mpr ⟨u,hu,rfl⟩
  apply Rat.le_trans (chain_dist _ (corner (z.reference (faceNo D u)) r) _)
  have := actual_near z fbig (ExteriorRoute.patch_bound reg.join reg.attachment hit) r
  have := pressed z fine hu r
  have := radius_mono _ _ qbig
  have : radius 1950 + 2 * radius 2000 ≤ radius 1900 := by decide +kernel
  grind only

theorem bound_ext {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) (fbig : 1200 ≤ f) {j : Nat} (hj : j < 561) (r : Fin 3) :
    n1 (sub (corner (z.localActual j) r)
      (fpPt (SectionJ.Labels.labelAt (F0 j) r))) ≤ radius 1900 := by
  have h : j < 1797 := by omega
  have eq := congrArg (fun T => corner T r) (z.placement fine ready j h)
  simp only [Scene.localRef,corner_permute,ideal,upper_nominal_corner _ _ _ _ hj,
    literal_corner _ _ canonical_footprint _ h] at eq
  rw [Scene.localActual,corner_permute,← eq]
  exact Rat.le_trans (actual_near z fbig (ExteriorRoute.face_bound reg.join reg.attachment j h) _)
    (radius_mono _ _ (by decide))

end
end Bridge.Forward.Mixed
