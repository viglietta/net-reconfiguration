import Bridge.ChildSides

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
open SourcePlacement SourceReferencePlanes SourceChainSupport
open ExtraAngle (alpha beta)
set_option maxHeartbeats 480000

def panel (ss : List Sample) (a b : Sample) :=
  VertexSupport (plane (samplePoint a,origin,samplePoint b)) (bare ss)

structure Fold (ss : List Sample) (a x z b : Sample) (ρ : Rat) : Prop where
  gap : Gap x z ρ
  above : x.1 < a.1
  below : b.1 < z.1
  x0 : 0 < x.1
  z1 : z.1 ≤ 1
  prev : panel ss a x
  here : panel ss x z
  next : panel ss z b
  pos : 0 < tilt x.1 z.1 ρ
  top : tilt x.1 z.1 ρ < (edgeGradient a x).2 - (edgeGradient x z).2
  bot : tilt x.1 z.1 ρ < (edgeGradient x z).2 - (edgeGradient z b).2
  margin : 4*tilt x.1 z.1 ρ < -(edgeGradient x z).1

variable {ss : List Sample} {a x z b y : Sample} {ρ : Rat}

theorem panel.at_sample (p : panel ss x z) (gap : z.1 < x.1) (mem : y ∈ ss) :
    planeValue (edgeGradient x z) y ≤ 0 ∧
      (planeValue (edgeGradient x z) y = 0 → y = x ∨ y = z) := by
  rw [panel,plane_left x z (Rat.ne_of_gt gap)] at p
  obtain ⟨s,e⟩ := on_bare p mem
  have side := left_side x z (samplePoint y) (edgeGradient_incidence x z (Rat.ne_of_gt gap)).1
  have eq : signedSide (Face.left x z).facet (samplePoint y) = planeValue (edgeGradient x z) y := by
    rw [side]
    simp only [leftValue,samplePoint,planeValue]
    grind only
  rw [eq] at s e
  refine ⟨s,fun h => ?_⟩
  have v := e.mp h
  change samplePoint y = samplePoint x ∨ samplePoint y = origin ∨ samplePoint y = samplePoint z at v
  simp only [samplePoint,origin,Q3.mk.injEq] at v
  grind

private theorem turn_bound {s k h t u : Rat}
    (pos : 0 < s) (big : s < k) (a : t ≤ 0) (b : u ≤ 0)
    (e : t = u-k*h) : t+s*h ≤ 0 ∧ (t+s*h = 0 → h = 0 ∧ t = 0) := by
  by_cases low : h < 0
  · have n := Rat.mul_pos pos (show 0 < -h by grind only)
    grind only
  by_cases hi : 0 < h
  · have n := Rat.mul_pos (show 0 < k-s by grind only) hi
    grind only
  have eq : h = 0 := by grind only
  rw [eq]
  grind only

theorem Fold.supports (h : Fold ss a x z b ρ) :
    ∀ t ∈ Stars.extraStar (samplePoint x) (samplePoint z) (Faces.tip x z ρ),
      VertexSupport (plane t) (bare ss) := by
  have order : z.1 < x.1 := by have := h.gap.lower; grind only
  obtain ⟨up,dn,mid⟩ := h.gap.positive
  obtain ⟨rp,rq,rm,lm⟩ := h.gap.ports h.x0 h.z1 h.margin
  have test (t : Stars.Face) (ok : ccw t) (p : Q3)
      (cert : signedSide (plane t) p ≤ 0 ∧ (signedSide (plane t) p = 0 → corner (plane t) p)) :
      exactAt (plane t) p := ⟨cert.1,cert.2,fun j => contacts ok j⟩
  have all (p : Q3) (m : p ∈ bare ss) :
      exactAt (plane (highFace x z ρ)) p ∧ exactAt (plane (lowFace x z ρ)) p ∧
      exactAt (plane (midFace x z ρ)) p := by
    refine ⟨test _ up p ?_,test _ dn p ?_,test _ mid p ?_⟩
    all_goals
      rcases List.mem_cons.mp m with rfl|m
      · first
        | exact ⟨Rat.le_of_lt lm,fun v => False.elim ((Rat.ne_of_lt lm) v)⟩
        | exact ⟨by rw [contacts up (p:=origin) (Or.inr (.inl rfl))]; exact Rat.le_refl,
            fun _ => .inr (.inl rfl)⟩
        | exact ⟨by rw [contacts dn (p:=origin) (.inl rfl)]; exact Rat.le_refl,
            fun _ => .inl rfl⟩
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨by grind only,fun _ => by grind only⟩
      obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,k,l⟩ := h.gap.column y
      obtain ⟨neg,zero⟩ := h.here.at_sample order mem
      obtain ⟨i1,i2⟩ := edgeGradient_incidence x z (Rat.ne_of_gt order)
    · have ia := (edgeGradient_incidence a x (Rat.ne_of_gt h.above)).2
      have ea := plane_difference (edgeGradient x z) (edgeGradient a x) x y i1 ia
      have pair := turn_bound (h:=y.1-x.1) h.pos h.top neg
        (h.prev.at_sample h.above mem).1 (by grind only)
      rw [j]
      refine ⟨pair.1,fun eq => ?_⟩
      obtain ⟨same,v⟩ := pair.2 eq
      have ey : y = x := (zero v).resolve_right (by grind only)
      exact .inl (congrArg samplePoint ey)
    · have ib := (edgeGradient_incidence z b (Rat.ne_of_gt h.below)).1
      have eb := plane_difference (edgeGradient x z) (edgeGradient z b) z y i2 ib
      have pair := turn_bound (h:=z.1-y.1) h.pos h.bot neg
        (h.next.at_sample h.below mem).1 (by grind only)
      rw [k,show ∀ s v : Rat, v-s*(y.1-z.1) = v+s*(z.1-y.1) by intros; grind only]
      refine ⟨pair.1,fun eq => ?_⟩
      obtain ⟨same,v⟩ := pair.2 eq
      have ey : y = z := (zero v).resolve_left (by grind only)
      exact .inr (.inl (congrArg samplePoint ey))
    · rw [l]
      refine ⟨neg,fun eq => ?_⟩
      rcases zero eq with rfl|rfl
      · exact .inr (.inl rfl)
      · exact .inl rfl
  intro t ht u hu
  simp only [Stars.extraStar,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact (all u hu).2.1
  · exact (all u hu).2.2
  · exact (all u hu).1

end Bridge.Roof
