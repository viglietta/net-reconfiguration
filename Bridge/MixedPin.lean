import Bridge.MixedLowTable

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

theorem weak_limit {E x y a b : Point Rat} (norm : n1 E ≤ 16)
    (l : n1 (sub x a) ≤ radius 1900) (r : n1 (sub y b) ≤ radius 1900)
    (h : 0 < PropW.side E x y) :
    -radius 1800 ≤ PropW.side E a b := by
  rw [det_diff] at h ⊢
  have := perturb norm l
  have := perturb norm r
  have : 2 * radius 1896 ≤ radius 1800 := by decide +kernel
  grind only

private theorem horizontal {a b x y : Rat} (norm : a.abs + b.abs = 16)
    (hx : 1/16 ≤ x ∧ x ≤ 1/2) (hy : 1/4 ≤ y ∧ y ≤ 2/3)
    (tilt : b ≤ 1/100) (row : -1/100 ≤ a*y+b*x) : 1 ≤ a := by
  by_cases pa : 1 ≤ a
  · exact pa
  by_cases low : a ≤ -1
  · have := Rat.mul_le_mul_of_nonneg_right low (show 0 ≤ y by grind only)
    have := Rat.mul_le_mul_of_nonneg_right tilt (show 0 ≤ x by grind only)
    grind only
  have ab := abs_le_of a 1 (by grind only) (by grind only)
  have ub : b ≤ -15 := by unfold Rat.abs at norm; split at norm <;> split at norm <;> grind only
  have := Rat.mul_le_mul_of_nonneg_right (show a ≤ 1 by grind only) (show 0 ≤ y by grind only)
  have := Rat.mul_le_mul_of_nonneg_right ub (show 0 ≤ x by grind only)
  grind only

theorem pin {c : Nat} {E w : Point Rat} (hc : c < 2) (norm : n1 E = 16)
    (offset : witness c w)
    (line : -radius 1800 ≤ PropW.side E (limit c) (limit (1-c)))
    (row : -radius 1800 ≤ PropW.side E w (limit c)) :
    Slope true E ∧ sideY c E ≤ radius 1800 := by
  let x := if c = 0 then w.1 else 1-w.1
  have hb : sideY c E ≤ radius 1800 := by
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    · change -radius 1800 ≤ PropW.side E (0,0) (1,0) at line
      change E.2 ≤ _
      simp only [PropW.side,det,sub] at line
      grind only
    · change -radius 1800 ≤ PropW.side E (1,0) (0,0) at line
      change -E.2 ≤ _
      simp only [PropW.side,det,sub] at line
      grind only
  have t : E.1.abs + (sideY c E).abs = 16 := by
    unfold sideY
    split
    · exact norm
    · rw [Rat.abs_neg]; exact norm
  have e : PropW.side E w (limit c) = E.1*(-w.2) + sideY c E*x := by
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    · change PropW.side E w (0,0) = E.1*(-w.2) + E.2*w.1
      simp only [PropW.side,det,sub]; grind only
    · change PropW.side E w (1,0) = E.1*(-w.2) + -E.2*(1-w.1)
      simp only [PropW.side,det,sub]; grind only
  rw [e] at row
  have tiny : radius 1800 ≤ 1/100 := by decide +kernel
  dsimp only [witness] at offset
  exact ⟨⟨by rw [norm]; exact Rat.le_refl,horizontal t (x:=x) (y:=-w.2) ⟨offset.1,offset.2.1⟩
    offset.2.2 (Rat.le_trans hb tiny) (by grind only)⟩,hb⟩

theorem pin_clear {c : Nat} {E : Point Rat} (hc : c < 2) (slope : Slope true E)
    (tilt : sideY c E ≤ radius 1800) :
    radius 1854 ≤ PropW.side E (limit c) (limit 2) ∧
    radius 1854 ≤ PropW.side E (limit c) (1/2,centerY) := by
  have x : 1 ≤ E.1 := slope.2
  have formula (t : Rat) :
      PropW.side E (limit c) (1/2,t) = E.1*t - sideY c E / 2 := by
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    · change PropW.side E (0,0) (1/2,t) = E.1*t - E.2/2
      simp only [PropW.side,det,sub]; grind only
    · change PropW.side E (1,0) (1/2,t) = E.1*t - -E.2/2
      simp only [PropW.side,det,sub]; grind only
  have any (t : Rat) (pos : 0 ≤ t) (low : radius 1854 + radius 1800 / 2 ≤ t) :
      radius 1854 ≤ PropW.side E (limit c) (1/2,t) := by
    rw [formula t]
    have := Rat.mul_le_mul_of_nonneg_right x pos
    grind only
  exact ⟨any rootY (by decide +kernel) (by decide +kernel),
    any centerY (by decide +kernel) (by decide +kernel)⟩

end
end Bridge.Forward.Mixed
