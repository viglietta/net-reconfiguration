import Bridge.OtherTips

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
set_option maxHeartbeats 450000

def bare (ss : List Sample) := origin :: port :: ss.map samplePoint
def corner (f : Facet) (u : Q3) := u = f.p0 ∨ u = f.p1 ∨ u = f.p2
def exactAt (f : Facet) (u : Q3) := signedSide f u ≤ 0 ∧ (signedSide f u = 0 ↔ corner f u)

def pinned (ss : List Sample) (f : Facet) (x z : Sample) (ρ : Rat) :=
  corner f (Faces.tip x z ρ) ∨
  (corner f port ∧ corner f (samplePoint x) ∧ corner f (samplePoint z)) ∨
  ∃ y ∈ ss, corner f (samplePoint y) ∧ (y.1 < z.1 ∨ x.1 < y.1)

def regularFace (ss : List Sample) (t : Stars.Face) :=
  ccw t ∧ VertexSupport (plane t) (bare ss)

variable {ss : List Sample} {f : Facet} {x z y : Sample} {ρ : Rat}

theorem on_bare (h : VertexSupport f (bare ss)) (mem : y ∈ ss) :
    exactAt f (samplePoint y) :=
  h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)))

theorem contacts {t : Stars.Face} (h : ccw t) {p : Q3} (c : corner (plane t) p) :
    signedSide (plane t) p = 0 := by
  have i := incidence t h
  rcases c with rfl | rfl | rfl
  · exact i.1
  · exact i.2.1
  · exact i.2.2

theorem across {a b u : Q3} (h : regularFace ss (a,b,Faces.tip x z ρ))
    (mem : u ∈ bare ss) (n : u ≠ a) (m : u ≠ b) (k : u ≠ Faces.tip x z ρ) :
    Across (plane (a,b,Faces.tip x z ρ)) x z ρ a b u := by
  obtain ⟨i,j,l⟩ := incidence _ h.1
  obtain ⟨s,e⟩ := h.2 _ mem
  refine ⟨rfl,l,i,j,?_⟩
  have no : ¬(u = a ∨ u = b ∨ u = Faces.tip x z ρ) := by grind only
  have := mt e.mp no
  grind only

theorem tip_test {t : Stars.Face} (ok : regularFace ss t)
    (pos : 0 < x.1-z.1) (small : x.1-z.1 ≤ 1/4)
    (mx : x ∈ ss) (mz : z ∈ ss)
    (tri : ∀ a ∈ Stars.extraStar (samplePoint x) (samplePoint z) (Faces.tip x z ρ),
      regularFace ss a)
    (pin : pinned ss (plane t) x z ρ) : exactAt (plane t) (Faces.tip x z ρ) := by
  obtain ⟨al,be,_⟩ := Split.denominator pos small
  have bp : 0 < ExtraAngle.beta x.1 z.1 := by grind only
  have gap : z.1 < x.1 := by grind only
  have right := tri (samplePoint z,samplePoint x,Faces.tip x z ρ) (by simp [Stars.extraStar])
  have down := tri (origin,samplePoint z,Faces.tip x z ρ) (by simp [Stars.extraStar])
  have up := tri (samplePoint x,origin,Faces.tip x z ρ) (by simp [Stars.extraStar])
  have yx : (Faces.tip x z ρ).x < 1/2 := by
    simp only [Faces.tip,ExtraAngle.extra,ExtraAngle.L,ExtraAngle.column,
      ExtraAngle.scale,ExtraAngle.add]
    unfold ExtraAngle.beta
    grind only
  have fin (h : signedSide (plane t) (Faces.tip x z ρ) < 0) :
      exactAt (plane t) (Faces.tip x z ρ) :=
    ⟨Rat.le_of_lt h,⟨fun e => False.elim ((Rat.ne_of_lt h) e),
      fun e => contacts ok.1 e⟩⟩
  rcases pin with here|⟨r,a,b⟩|⟨y,m,h,c⟩
  · have e := contacts ok.1 here
    exact ⟨by rw [e]; exact Rat.le_refl,iff_of_true e here⟩
  · have ne (s : Sample) : port ≠ samplePoint s := by
      intro h
      have := congrArg Q3.x h
      simp only [port,samplePoint] at this
      grind only
    have nt : port ≠ Faces.tip x z ρ := by
      intro h
      have := congrArg Q3.x h
      simp only [port] at this
      grind only
    have g := across right (by simp [bare]) (ne _) (ne _) nt
    exact fin (opposite_tip (g := plane (samplePoint z,samplePoint x,Faces.tip x z ρ))
      rfl gap al (contacts ok.1 r) (contacts ok.1 a) (contacts ok.1 b)
      ⟨g.height,g.atTip,g.second,g.first,g.below⟩)
  · have nt : samplePoint y ≠ Faces.tip x z ρ := by
      intro eq
      have := congrArg Q3.x eq
      simp only [samplePoint] at this
      grind only
    have ne : samplePoint y ≠ origin := by
      intro eq
      have := congrArg Q3.x eq
      simp only [samplePoint,origin] at this
      grind only
    have mem : samplePoint y ∈ bare ss := by simp [bare,List.mem_map_of_mem m]
    have left := (ok.2 origin (by simp [bare])).1
    rcases c with low|high
    · have nz : samplePoint y ≠ samplePoint z := by
        intro eq
        have := congrArg Q3.y eq
        simp only [samplePoint] at this
        grind only
      exact fin (other_tip rfl gap al bp left (contacts ok.1 h)
        (.inl ⟨low,(on_bare ok.2 mz).1,across down mem ne nz nt⟩))
    · have nx : samplePoint y ≠ samplePoint x := by
        intro eq
        have := congrArg Q3.y eq
        simp only [samplePoint] at this
        grind only

      have g := across up mem nx ne nt
      exact fin (other_tip (g := plane (samplePoint x,origin,Faces.tip x z ρ)) rfl gap al bp
        left (contacts ok.1 h) (.inr ⟨high,(on_bare ok.2 mx).1,
          ⟨g.height,g.atTip,g.second,g.first,g.below⟩⟩))

end Bridge.Roof
