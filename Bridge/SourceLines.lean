import Bridge.Concrete
import Bridge.ChainReady

namespace Bridge.Correct
open SingleCut Padded ConvexUnfolding SectionC
open SourceReferenceGradients SourceSlopeOrder SourceReferenceCurvature
open SourcePlacement SourceCurvatureCycle DyadicBounds
open Chain Chain.Patch Lean.Grind
set_option maxHeartbeats 500000
noncomputable section

structure Small (g : Line) : Prop where
  slope : -1 ≤ g.m ∧ g.m ≤ 1
  intercept : 0 ≤ g.c ∧ g.c ≤ 1/4

private theorem slope_estimate {x : Sample} {g : Line} (hz : Roof.zone x)
    (hx : g.m*x.1 + g.c = x.2) (c : 0 ≤ g.c ∧ g.c ≤ 2*radius 353) : Small g := by
  obtain ⟨low,_,pos,bound⟩ := hz
  have r : 2*radius 353 < centerY/2 := by decide +kernel
  have l : 2*radius 353 ≤ 1/4 := by decide +kernel
  have xp : 0 < x.1 := by grind only
  exact ⟨⟨Rat.le_of_mul_le_mul_right (by grind only) xp,
    Rat.le_of_mul_le_mul_right (by grind only) xp⟩,c.1,by grind only⟩

variable {ι : Type} (d : Problem ι) {p q L : Nat}

theorem before_line {a x : Sample} (gap : x.1 < a.1) (hz : Roof.zone x)
    (prev : Roof.straight d p q (samplePoint a,origin,samplePoint x)) :
    Small (through a x) := by
  have ne := Rat.ne_of_gt gap
  obtain ⟨u,v⟩ := Roof.line_bounds d gap prev hz (edgeGradient_incidence a x ne).2
  exact slope_estimate hz (incidence a x ne).2 (by simp only [through]; grind only)

theorem after_line {x : Sample} {cs : List Sample} (ord : YOrder x cs)
    (hz : Roof.zone x) (sides : ∀ z tail, cs = z::tail →
      Roof.straight d p q (samplePoint x,origin,samplePoint z)) :
    Small (through x (cs.headD (0,0))) := by
  cases cs with
  | nil =>
    have xp := yorder_positive x [] ord
    have e := (incidence x (0,0) (Rat.ne_of_gt xp)).1
    rw [List.headD_nil,terminal]
    rw [terminal] at e
    exact slope_estimate hz e (by simp only [base]; have := radius_pos 353; grind only)
  | cons z cs =>
    change Small (through x z)
    have ne := Rat.ne_of_gt ord.1
    have next := sides z cs rfl
    obtain ⟨u,v⟩ := Roof.line_bounds d ord.1 next hz (edgeGradient_incidence x z ne).1
    exact slope_estimate hz (incidence x z ne).1 (by simp only [through]; grind only)

theorem mass_lower (fine : Precision d p q L) (v : Point d) (h : v ∈ column d) :
    unit d/8 ≤ scale q * scale q * preliminary d p v := by
  have lo := (preliminary_close d fine.two fine.fine v h).1
  have min := minimum d v h
  have qr : radius q ≤ 1/2 :=
    Rat.le_trans (radius_mono 1 q (by have := fine.scale; omega)) (by decide +kernel)
  have sc : 1/2 ≤ scale q := by unfold scale; grind only
  have pos := unit_pos d
  have v2 := Rat.mul_le_mul_of_nonneg_right qr (Rat.le_of_lt pos)
  have pos' : 0 ≤ preliminary d p v := by grind only
  have a := Rat.mul_le_mul_of_nonneg_right sc pos'
  have b := Rat.mul_le_mul_of_nonneg_right sc
    (Rat.mul_nonneg (Rat.le_of_lt (Roof.compression d fine).1) pos')
  grind only

end
end Bridge.Correct
