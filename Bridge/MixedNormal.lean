import Bridge.MixedBarrier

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

private theorem scaled {t : Rat} (p : 0 < t) (x : Rat) : (t*x).abs = t*x.abs := by
  by_cases h : 0 ≤ x
  · rw [Rat.abs_of_nonneg h,Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.le_of_lt p) h)]
  · have g : 0 ≤ -x := by grind only
    rw [← Rat.abs_neg (x:=x),← Rat.abs_neg (x:=t*x),← Rat.mul_neg,
      Rat.abs_of_nonneg g,Rat.abs_of_nonneg (Rat.mul_nonneg (Rat.le_of_lt p) g)]

theorem normalize_axis {A B : Triangle Rat} (h : Drawing.Apart A B) :
    ∃ E, n1 E = 16 ∧ ∀ r s, 0 < PropW.side E (corner A r) (corner B s) := by
  obtain ⟨d,o,lo,hi⟩ := h
  have hp : 0 < n1 d := by
    have p := lo 0
    unfold n1
    by_cases g : 0 < d.1.abs+d.2.abs
    · exact g
    have := le_abs d.1
    have := neg_abs_le d.1
    have := le_abs d.2
    have := neg_abs_le d.2
    have x : d.1 = 0 := by grind only
    have y : d.2 = 0 := by grind only
    simp only [PropW.side,det,x,y,Rat.zero_mul] at p
    grind only
  let t := 16/n1 d
  have tp : 0 < t := by
    rw [show t = 16/n1 d from rfl,Rat.div_def]
    exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr hp)
  refine ⟨smul t d,?_,fun r s => ?_⟩
  · simp only [n1,smul,scaled tp,← Rat.mul_add]
    exact Rat.div_mul_cancel (Rat.ne_of_gt hp)
  · have h : 0 < PropW.side d (corner A r) (corner B s) := by
      have l := lo r
      have m := hi s
      rw [det_diff] at l m ⊢
      grind only
    have eq : PropW.side (smul t d) (corner A r) (corner B s) =
        t * PropW.side d (corner A r) (corner B s) := by
      simp only [smul,PropW.side,det]; grind only
    rw [eq]
    exact Rat.mul_pos tp h

variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

def bottom (I : Instance n) := cap (Sequence.flags I.problem) 4

theorem support {j : Nat} (h : Paid z (bottom I) j) :
    ∃ E, n1 E = 16 ∧ ∀ v, onFace (bottom I) v → ∀ r, 0 < PropW.side E (Y z j r) (X z (bottom I) v) := by
  obtain ⟨E,norm,sep⟩ := normalize_axis (Drawing.Apart.symm h)
  refine ⟨E,norm,fun v _ r => ?_⟩
  rw [Y,Scene.localActual,corner_permute,X]
  exact sep _ _

end
end Bridge.Forward.Mixed
