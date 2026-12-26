import Bridge.MixedMarks
import Bridge.MixedPass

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

theorem perturb {E x y : Point Rat} (norm : n1 E ≤ 16) (near : n1 (sub x y) ≤ radius 1900) :
    - radius 1896 ≤ det E x - det E y ∧ det E x - det E y ≤ radius 1896 := by
  have d := Rat.le_trans (det_abs_le E (sub x y))
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left near (n1_nonneg E))
      (Rat.mul_le_mul_of_nonneg_right norm (radius_nonneg _)))
  have mul : 16*radius 1900 = radius 1896 := by decide +kernel
  have a := le_abs (det E (sub x y))
  have b := neg_abs_le (det E (sub x y))
  have e : det E (sub x y) = det E x - det E y := by simp only [det,sub]; grind only
  grind only

theorem det_diff (E x y : Point Rat) : PropW.side E x y = det E y - det E x := by
  simp only [PropW.side,det,sub]
  grind only

theorem limit_move {E x y a b : Point Rat} (norm : n1 E ≤ 16)
    (l : n1 (sub x a) ≤ radius 1900) (r : n1 (sub y b) ≤ radius 1900)
    (h : radius 1854 ≤ PropW.side E a b) :
    0 < PropW.side E x y := by
  rw [det_diff] at h ⊢
  have := perturb norm l
  have := perturb norm r
  have : 2 * radius 1896 < radius 1854 := by decide +kernel
  grind only

def sourceStrict (E : Point Rat) (c : Nat) (u : Face) :=
  ∀ v, onFace u v → v ≠ c → radius 1854 ≤ PropW.side E (limit c) (limit v)

def outerStrict (E : Point Rat) (c j : Nat) (i : Fin 3) :=
  ∀ r : Fin 3, r ≠ i → radius 1854 ≤ PropW.side E (fpPt (extName j r)) (limit c)

theorem barrier {L : Nat} (fine : Precision I.problem p q L) (ready : Canonical reg mask)
    (qbig : 2000 ≤ q) (fbig : 1200 ≤ f) {c j : Nat} (hc : c < 2) (hj : j < 561)
    {u : Face} (hu : listed I u)
    (E : Point Rat) (norm : n1 E ≤ 16) (i : Fin 3) (lab : extName j i = c)
    (left : sourceStrict E c u) (right : outerStrict E c j i)
    (cross : onFace u c → 0 < PropW.side E (Y z j i) (X z u c)) :
    Paid z u j := by
  apply actual_axis z hu E
  intro v hv r
  by_cases ne : v ≠ c
  · refine limit_move norm (bound_ext z fine ready fbig hj r) (x_bound z fine qbig fbig hu hv) ?_
    have l := left v hv ne
    by_cases h : r = i
    · rw [h,show SectionJ.Labels.labelAt (F0 j) i = c from lab,roots (by omega : c < 3)]
      exact l
    · have a := right r h
      unfold extName at a
      rw [det_diff] at l a ⊢
      have := radius_pos 1854
      grind only
  · have : v = c := Classical.byContradiction ne
    subst v
    by_cases h : r = i
    · exact h ▸ cross hv
    · exact limit_move norm (bound_ext z fine ready fbig hj r) (x_bound z fine qbig fbig hu hv)
        (right r h)

theorem marked {L : Nat} (fine : Precision I.problem p q L) (ready : Canonical reg mask)
    (qbig : 2000 ≤ q) (fbig : 1200 ≤ f)
    (routing : Routing.At (reg.full.kept mask) (Sequence.flags I.problem))
    {c j : Nat} (hc : c < 2) (hj : j < 561)
    {u : Face} (hu : listed I u) (un : Split reg mask u j)
    {down : Bool} (E : Point Rat) (slope : Slope down E) (i : Fin 3) (lab : extName j i = c)
    (left : sourceStrict E c u) (right : outerStrict E c j i)
    (a : Attach reg mask (cap (Sequence.flags I.problem) (origin down c)) c j i) :
    Paid z u j := by
  apply barrier z fine ready qbig fbig hc hj hu E slope.1 i lab left right
  intro m
  rw [← a.exact z]
  rcases advance z fine qbig routing hc hu m E slope with same|moved
  · exact False.elim ((a.push same).clash hu (by omega) un)
  · exact moved

end
end Bridge.Forward.Mixed
