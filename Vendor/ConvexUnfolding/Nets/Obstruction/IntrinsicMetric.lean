module

public import ConvexUnfolding.Nets.Obstruction.SectionMetric
public import ConvexUnfolding.Nets.Unfoldings.ChildPlacement

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Recovering intrinsic angles from independently developed physical facets
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.IntrinsicMetric

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionI.Strong.FanOrder (rot cr vsub)
open TriangleAngles (radial interiorAngle)
open SectionMetric (ray2 ray3 coefficient)

private theorem cross_orient (o a b : Point Rat) : det (sub a o) (sub b o)=orient o a b := rfl

theorem metric_angle (s : SpatialTriangle) (o a b z u v : Point Rat)
    (hu : Develops (⟨o,a,b⟩ : Triangle Rat) s) (hv : Develops (⟨z,u,v⟩ : Triangle Rat) s)
    (hp : 0<orient o a b) (hq : 0<orient z u v) :
    interiorAngle o a b hp=interiorAngle z u v hq := by
  obtain ⟨eA,eB,eC⟩ := develops_realizes _ _ 0 hu
  obtain ⟨fA,fB,fC⟩ := develops_realizes _ _ 0 hv
  have p := lagrange (sub a o) (sub b o)
  have q := lagrange (sub u z) (sub v z)
  rw [cross_orient] at p q
  have e1 : sq (sub a o)=sq (sub u z) := eA.trans fA.symm
  have e2 : dot (sub a o) (sub b o)=dot (sub u z) (sub v z) := eB.trans fB.symm
  have e3 : sq (sub b o)=sq (sub v z) := eC.trans fC.symm
  rw [e1,e2,e3] at p
  have hsq : orient o a b*orient o a b=orient z u v*orient z u v := by grind
  have eq : orient o a b=orient z u v := by rcases square_two_signs _ _ hsq with h|h <;> grind
  have er : radial o a b=radial z u v := Prod.ext e2 eq
  unfold interiorAngle
  congr 1

/-- Place the independently certified second facet in the frame of its
predecessor, matching both endpoints of their common edge. -/
theorem align_right (O A B C : Q3) (o a b z u v : Point Rat)
    (hl : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩)
    (hr : Develops (⟨z,u,v⟩ : Triangle Rat) ⟨O,B,C⟩)
    (hp : 0<orient o a b) (hq : 0<orient z u v) :
    ∃c, Develops (⟨o,b,c⟩ : Triangle Rat) ⟨O,B,C⟩ ∧ 0<orient o b c := by
  obtain ⟨su,st,sr⟩ := develops_realizes _ _ 0 hr
  have hlen : sq (sub b o)=sq (sub u z) := hl.2.1.trans hr.1.symm
  let g := dot (sub u z) (sub v z)
  let d := orient z u v
  have hv : orient o b a<0 := by unfold orient at hp ⊢; grind
  have harea : d*d=sq (sub b o)*sq (sub v z)-g*g := by
    have q := lagrange (sub u z) (sub v z)
    rw [cross_orient] at q
    rw [hlen]
    unfold d g; grind
  have hc := Development.oppositeTip_sound o b a g (sq (sub v z)) d (by grind) hq harea
  let c := oppositeTip o b a g d
  refine ⟨c,DeterministicTreeChecker.realizes_develops _ _ 0 ⟨hlen.trans su,hc.1.trans st,hc.2.1.trans sr⟩,?_⟩
  change 0<orient o b (oppositeTip o b a g d)
  rw [hc.2.2.1,if_neg (by grind)]
  exact hq

end ConvexUnfolding.SectionJ.IntrinsicMetric

#print axioms ConvexUnfolding.SectionJ.IntrinsicMetric.align_right
#print axioms ConvexUnfolding.SectionJ.IntrinsicMetric.metric_angle
