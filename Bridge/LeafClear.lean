import Bridge.LeafPoint

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
open SectionJ.Canonical SectionJ.Canonical.X1F
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
open GuardErrors
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

theorem rate_error {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) {j : Nat} (hj : j < 561) (r : Fin 3) :
    n1 (sub (sub (Y z j r) (fpPt (extName j r))) (smul (t k) (z.localSpeed j r))) ≤
      t k * t k * z.B := by
  have h : j < 1797 := by omega
  have eq := congrArg (fun T => corner T r) (z.placement fine ready j h)
  simp only [Scene.localRef,corner_permute,ideal,upper_nominal_corner _ _ _ _ hj,
    literal_corner _ _ canonical_footprint _ h] at eq
  rw [Y,Scene.localActual,corner_permute,extName,← eq]
  exact z.bound.near _ (ExteriorRoute.face_bound reg.join reg.attachment j h) _

theorem port_rise {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) {c j : Nat} (h : Leaf c j)
    (reserve : protection (Padded.count I.problem) ≤ fractionBits (Padded.count I.problem) f + 150)
    (m : Margins z.localSpeed (radius (protection (Padded.count I.problem)))) :
    0 < PropW.side (ray c) (Y z j (leafAt c)) (Y z 140 (portAt c)) := by
  obtain ⟨hc,hj,l,r,_⟩ := leaf_spec h
  have gap := leaf_margin z h m
  have norm := (leaf_geometry hc).1.1
  have cost := z.reserve _ reserve
  let E := ray c
  let Δ (i : Nat) (s : Fin 3) :=
    sub (sub (Y z i s) (fpPt c)) (smul (t k) (z.localSpeed i s))
  have left := rate_error z fine ready hj (leafAt c)
  have right := rate_error z fine ready (by decide : 140 < 561) (portAt c)
  rw [l] at left
  rw [r] at right
  let d := sub (Δ 140 (portAt c)) (Δ j (leafAt c))
  have lim : n1 d ≤ 2*(t k*t k*z.B) :=
    Rat.le_trans (n1_sub_le _ _) (by unfold Δ; grind only)
  have low := neg_abs_le (det E d)
  have hi := Rat.le_trans (det_abs_le E d) (Rat.mul_le_mul_of_nonneg_left lim (n1_nonneg E))
  have eq : det E d = PropW.side E (Y z j (leafAt c)) (Y z 140 (portAt c)) -
      t k * det E (sub (z.localSpeed 140 (portAt c)) (z.localSpeed j (leafAt c))) := by
    simp only [d,Δ,det,sub,smul,PropW.side]
    grind only
  rw [eq] at low hi
  have val := z.tie_cost E (Rat.le_trans norm (by decide))
  have := radius_pos (protection (Padded.count I.problem))
  have := Rat.mul_lt_mul_of_pos_left
    (show 2*n1 E*t k*z.B < det E (sub (z.localSpeed 140 (portAt c)) (z.localSpeed j (leafAt c)))
      by unfold E at *; grind only) z.bound.pos
  change 0 < PropW.side E _ _
  grind only

theorem leaves {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) (qbig : 2000 ≤ q) (fbig : 1200 ≤ f)
    (routing : Routing.At (reg.full.kept mask) (Sequence.flags I.problem))
    (reserve : protection (Padded.count I.problem) ≤ fractionBits (Padded.count I.problem) f + 150)
    (m : Margins z.localSpeed (radius (protection (Padded.count I.problem)))) : Leaves z := by
  intro c j u h hu ac
  obtain ⟨hc,hj,l,r,ext⟩ := leaf_spec h
  obtain ⟨slope,positive⟩ := leaf_geometry hc
  apply barrier z fine ready qbig fbig hc hj hu (ray c) slope.1 (leafAt c) l _ ext
  · intro cu
    have gap := port_rise z fine ready h reserve m
    rw [← leaf_anchor z ready hc r] at gap
    rcases advance z fine qbig routing hc hu cu (ray c) slope with same|rise
    · rw [same_actual z same]
      exact gap
    · change 0 < PropW.side _ (X z (floorFace I) c) _ at rise
      rw [det_diff] at gap rise ⊢
      grind only
  · intro v mem ne
    have big : 3 ≤ v := Nat.le_of_not_gt (fun small => ne (ac v mem small))
    rw [centre big]
    exact positive

end
end Bridge.Forward.Mixed
