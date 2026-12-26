import Bridge.CapGlue
import Bridge.CapAffine
import Bridge.CapWitness
import Bridge.EmitCross

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
open CanonicalTreeUnfolding ConnectedDevelopment SectionI.Strong MeshGlue
open SectionH.CountingExterior.ExteriorDecode ColumnFaces
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

abbrev tip (I : Instance n) := (Bridge.Column.build (Sequence.flags I.problem)).last
abbrev cornerAt (v : Nat) :=
  corner (z.actual (faceNo D (floorFace I))) (Fan.home D (faceNo D (floorFace I)) v)

theorem port_line (ready : Canonical reg mask) {E o : Point Rat}
    (half : ∀ i, SectionI.PropW.side E o (corner (z.actual (reg.join.face 140)) i) < 0)
    (v : Nat) (hv : v = 0 ∨ v = 1) : SectionI.PropW.side E o (cornerAt z v) < 0 := by
  obtain ⟨r,hr⟩ : ∃ r, SectionJ.Labels.labelAt (F0 140) r = v := by
    rcases hv with rfl|rfl
    · exact ⟨0,by decide +kernel⟩
    · exact ⟨2,by decide +kernel⟩
  have hu := SectionJ.AssemblyView.original_mask_unfolding M mask (Fan.valid reg)
    z.route z.X z.frame.actual
  have e := (floor_corner reg hv).trans (ext_name reg (by decide : 140 < 1797) (by omega) r hr).symm
  have same := (GuardHinge.agree reg.mesh (Fan.valid reg) hu.1 z.glued.2.2 (floor_joint ready) e).1
  unfold cornerAt
  rw [show corner (z.actual _) _ = corner (z.actual _) _ from same]
  exact half _

theorem cap_error {L : Nat} (fine : Chain.Precision I.problem p q L)
    (qbig : 2000 ≤ q) (fbig : 1200 ≤ f) {v : Nat} (hv : onFace (floorFace I) v) :
    n1 (sub (cornerAt z v) (limit v)) ≤ radius 1900 := by
  have m := bound_at z fine qbig fbig (floor_list I) (Fan.home D (faceNo D (floorFace I)) v)
  rw [Fan.read reg (floor_list I) hv] at m
  exact m

def PortClear : Prop :=
  ∀ j, j < 561 → CanB.bList.contains j = false →
    Drawing.Apart (z.actual (reg.join.face 140)) (z.actual (reg.join.face j))

theorem cap_barrier {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) (qbig : 2000 ≤ q) (fbig : 1200 ≤ f)
    (port : PortClear z) {j : Nat} (hj : j < 561) (opposed : CanB.bList.contains j = false)
    (cross : hasBoundary 4 j 0 = true) : Paid z (floorFace I) j := by
  obtain ⟨E,o,front,others⟩ := port j hj opposed
  have a := port_line z ready front 0 (.inl rfl)
  have b := port_line z ready front 1 (.inr rfl)
  have third : SectionI.PropW.side E o (cornerAt z (tip I)) < 0 := by
    obtain ⟨v,ok⟩ := below cross
    let r : Fin 3 := ⟨v%3,Nat.mod_lt _ (by decide)⟩
    let w := fpPt (SectionJ.Labels.labelAt (F0 j) r)
    obtain ⟨nw,x,y,t⟩ := of_decide_eq_true ok
    have near := bound_ext z fine ready fbig hj r
    rw [Scene.localActual,corner_permute] at near
    have da := cap_error z fine qbig fbig (v:=0) (.inl rfl)
    have db := cap_error z fine qbig fbig (v:=1) (.inr (.inl rfl))
    have dc := cap_error z fine qbig fbig (v:=tip I) (.inr (.inr rfl))
    rw [show limit (tip I) = limit 3 from centre (Bridge.Column.built _).2.1] at dc
    have na : n1 (limit 0) ≤ 4 := by decide +kernel
    have nb : n1 (limit 1) ≤ 4 := by decide +kernel
    have nc : n1 (limit 3) ≤ 4 := by decide +kernel
    exact extend_line a b (others ((order reg j).index r))
      (actual_sign na nb nc da db dc (by decide +kernel))
      (actual_sign nb na nw db da near x)
      (actual_sign nb nc nw db dc near y)
      (actual_sign nc na nw dc da near t)
  refine ⟨E,o,?_,others⟩
  intro r
  let v := GuardOrder.label D (faceNo D (floorFace I)) r
  have hit : v = 0 ∨ v = 1 ∨ v = tip I := Fan.corner_label reg (floor_list I) r
  have eq : Fan.home D (faceNo D (floorFace I)) v = r :=
    Fan.home_read reg.mesh (Fan.bound reg (floor_list I)) rfl
  change SectionI.PropW.side E o (corner (z.actual (faceNo D (floorFace I))) r) < 0
  rw [← eq]
  change SectionI.PropW.side E o (cornerAt z v) < 0
  rcases hit with e|e|e
  · rw [e]; exact a
  · rw [e]; exact b
  · rw [e]; exact third

theorem covered {L : Nat} (fine : Chain.Precision I.problem p q L) (ready : Canonical reg mask)
    (qbig : 2000 ≤ q) (fbig : 1200 ≤ f) (port : PortClear z) (upper : ACap z) : Protected z := by
  intro a j ha hj plan _ split
  by_cases h : a < 2
  · exact upper a h j (by omega) (a_side h plan) split
  have : a = 4 := by omega
  subst a
  rcases b_side plan with e|e|e|⟨side,cross⟩
  · exact False.elim (joined ready (.inl e) split)
  · exact False.elim (joined ready (.inr (.inl e)) split)
  · exact False.elim (joined ready (.inr (.inr e)) split)
  · exact cap_barrier z fine ready qbig fbig port hj side cross

end
end Bridge.Forward.Mixed
