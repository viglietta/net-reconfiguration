import Bridge.MixedDistance
import Bridge.RootAxis

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
open Fan Fan.Root Chain Chain.Cuts.FanPath
open CanonicalTreeUnfolding ConnectedDevelopment SectionI.Strong
open GuardErrors MeshGlue

variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

def X (u : Face) (v : Nat) := corner (z.actual (faceNo D u)) (home D (faceNo D u) v)
def Y (j : Nat) (r : Fin 3) := corner (z.localActual j) r

theorem x_bound {L : Nat} (fine : Precision I.problem p q L)
    (qbig : 2000 ≤ q) (fbig : 1200 ≤ f) {u : Face} (hu : listed I u) {v : Nat} (m : onFace u v) :
    n1 (sub (X z u v) (limit v)) ≤ radius 1900 := by
  have h := bound_at z fine qbig fbig hu (home D (faceNo D u) v)
  unfold faceNo at h
  rw [read reg hu m] at h
  exact h

theorem actual_axis {u : Face} (hu : listed I u) {j : Nat} (E : Point Rat)
    (h : ∀ v, onFace u v → ∀ r, 0 < PropW.side E (Y z j r) (X z u v)) : Paid z u j := by
  apply Drawing.Apart.symm
  apply nine E
  intro r s
  let v := GuardOrder.label D (faceNo D u) s
  have l : home D (faceNo D u) v = s := home_read reg.mesh (Fan.bound reg hu) rfl
  have a := h v (label_member (reg:=reg) hu s) ((order reg j).inverse.index r)
  rw [X,l,Y,Scene.localActual,corner_permute,inverse_index] at a
  exact a

theorem same_actual {u w : Face} {c : Nat}
    (h : Same D M mask c u w) : X z u c = X z w c := by
  have hu := SectionJ.AssemblyView.original_mask_unfolding M mask (Fan.valid reg) z.route z.X z.frame.actual
  have eq := SectionJ.VertexRays.identified_developed M mask z.actual hu.1 h
  unfold X
  simpa only [fin3_val] using eq

theorem move_actual {u w : Face} {c : Nat} (hu : listed I u) (hw : listed I w)
    (cu : onFace u c) (cw : onFace w c)
    (E : Point Rat) (norm : n1 E ≤ 128)
    (pos : err z < det E (sub (velocity z u c) (velocity z w c))) :
    0 < PropW.side E (X z w c) (X z u c) := by
  let J := position I.problem p q c
  let Δ (a : Face) := sub (sub (X z a c) J) (smul (t k) (velocity z a c))
  have cost (a : Face) (ha : listed I a) (ca : onFace a c) :
      n1 (Δ a) ≤ t k*t k*z.B := by
    have e := z.bound.near _ (Fan.bound reg ha) (home D (Fan.index D a) c)
    rw [location z ha ca] at e
    exact e
  have bound := Rat.le_trans (n1_sub_le (Δ u) (Δ w))
    (show _ ≤ 2*(t k*t k*z.B) by have := cost _ hu cu; have := cost _ hw cw; grind only)
  have lo := neg_abs_le (det E (sub (Δ u) (Δ w)))
  have hi := Rat.le_trans (det_abs_le E (sub (Δ u) (Δ w)))
    (Rat.mul_le_mul_of_nonneg_left bound (n1_nonneg E))
  have e : det E (sub (Δ u) (Δ w)) = PropW.side E (X z w c) (X z u c) -
      t k * det E (sub (velocity z u c) (velocity z w c)) := by
    simp only [Δ,det,sub,smul,PropW.side]
    grind only
  rw [e] at lo hi
  have h : 2 * n1 E * t k * z.B ≤ err z := z.tie_cost E norm
  have gap := Rat.mul_lt_mul_of_pos_left
    (show 2 * n1 E * t k * z.B < det E (sub (velocity z u c) (velocity z w c)) by grind only)
    z.bound.pos
  grind only

theorem travel {L : Nat} (fine : Precision I.problem p q L)
    (routing : Routing.At (reg.full.kept mask) (Sequence.flags I.problem))
    {u w : Face} {c : Nat} (hc : c < 2)
    (hu : listed I u) (hw : listed I w) (cu : onFace u c) (cw : onFace w c)
    (path : Pass (Sequence.flags I.problem) c u w)
    (E : Point Rat) (norm : n1 E ≤ 128)
    (out : ∀ i, Here I.problem i →
      1/16 ≤ dot E (sub (position I.problem p q c) (position I.problem p q i))) :
    Same D M mask c u w ∨ 0 < PropW.side E (X z w c) (X z u c) := by
  rcases path.move z routing fine hc E out with yes|gap
  · exact .inl yes
  right
  apply move_actual z hu hw cu cw E norm
  have h : err z < unit I.problem/64 := room z fine
  grind only

end
end Bridge.Forward.Mixed
