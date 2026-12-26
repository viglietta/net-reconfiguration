module

public import ConvexUnfolding.Nets.Obstruction.TrihedralFan
public import ConvexUnfolding.Nets.Obstruction.SectionPolygon
public import ConvexUnfolding.Nets.Obstruction.TriangleAngles

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The strict base-angle comparison for actual spatial and developed sections
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.SectionMetric

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalArea
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTriangleTransfer (embed)
open ConvexUnfolding.RationalDevelopmentCertificate
open TriangleAngles (interiorAngle norm)
open SectionI.Strong.FanOrder (vsub)

def ray2 (o a : Point Rat) (k : Rat) : Point Rat := (o.1+k*(a.1-o.1),o.2+k*(a.2-o.2))
def ray3 (o a : Q3) (k : Rat) : Q3 :=
  ⟨o.x+k*(a.x-o.x),o.y+k*(a.y-o.y),o.z+k*(a.z-o.z)⟩

theorem rescale (o a b : Point Rat) (O A B : Q3) (k l : Rat)
    (h : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩) :
    Develops (⟨o,ray2 o a k,ray2 o b l⟩ : Triangle Rat) ⟨O,ray3 O A k,ray3 O B l⟩ := by
  have src := develops_realizes _ _ 0 h
  simp only [Realizes,spatialData,sideU,sideV,embed_self] at src
  obtain ⟨ha,hp,hb⟩ := src
  have e2 (u v : Point Rat) (x y : Rat) : dot (sub (ray2 o u x) o) (sub (ray2 o v y) o)=x*y*dot (sub u o) (sub v o) := by
    unfold dot sub ray2; grind
  have e3 (u v : Q3) (x y : Rat) : dot3 (sub3 (ray3 O u x) O) (sub3 (ray3 O v y) O)=x*y*dot3 (sub3 u O) (sub3 v O) := by
    unfold dot3 sub3 ray3; grind
  have hf := triangle_third_sq (⟨o,ray2 o a k,ray2 o b l⟩ : Triangle Rat)
  dsimp only at hf
  dsimp only [Develops,sideU,sideV]
  simp only [embed_self]
  rw [hf,sq3_sub (sub3 (ray3 O A k) O) (sub3 (ray3 O B l) O)]
  simp only [sq,sq3,e2,e3]
  change dot (sub a o) (sub a o)=dot3 (sub3 A O) (sub3 A O) at ha
  change dot (sub b o) (sub b o)=dot3 (sub3 B O) (sub3 B O) at hb
  rw [ha,hb,hp]
  exact ⟨rfl,rfl,rfl⟩

theorem triangle_orientation (o a b : Point Rat) (k l : Rat) :
    orient o (ray2 o a k) (ray2 o b l)=k*l*orient o a b := by unfold ray2 orient; grind

/-- Positive edge coefficients defining the common section. -/
def coefficient (n O v : Q3) : Rat := (dot3 n (sub3 v O))⁻¹

/-- For two consecutive actual faces, the base angle in the physical section
is strictly smaller than its two developed pieces. -/
theorem developed_section_base (swap : Bool) (n O A B C : Q3) (o a b c : Point Rat)
    (hn : sq3 n=1) (hA : 0<dot3 n (sub3 A O)) (hB : 0<dot3 n (sub3 B O)) (hC : 0<dot3 n (sub3 C O))
    (hvol : FanCone.signedVolume ⟨O,A,B⟩ C≠0)
    (h1 : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩)
    (h2 : Develops (⟨o,b,c⟩ : Triangle Rat) ⟨O,B,C⟩)
    (hAB : 0<orient o a b) (hBC : 0<orient o b c)
    (href : 0<orient (SectionPolygon.chart swap n O B) (SectionPolygon.chart swap n O C) (SectionPolygon.chart swap n O A)) :
    let a' := ray2 o a (coefficient n O A)
    let b' := ray2 o b (coefficient n O B)
    let c' := ray2 o c (coefficient n O C)
    ∃h₁ : 0<orient b' c' o, ∃h₂ : 0<orient b' o a',
      AngleAddition.Before (interiorAngle _ _ _ href) (AngleAddition.add (interiorAngle _ _ _ h₁) (interiorAngle _ _ _ h₂)) := by
  let k := coefficient n O A
  let l := coefficient n O B
  let r := coefficient n O C
  have hk : 0<k := Rat.inv_pos.mpr hA
  have hl : 0<l := Rat.inv_pos.mpr hB
  have hr : 0<r := Rat.inv_pos.mpr hC
  let a' := ray2 o a k
  let b' := ray2 o b l
  let c' := ray2 o c r
  let A' := ray3 O A k
  let B' := ray3 O B l
  let C' := ray3 O C r
  have hab : 0<orient o a' b' := by
    show 0<orient o (ray2 o a k) (ray2 o b l)
    rw [triangle_orientation]; exact Rat.mul_pos (Rat.mul_pos hk hl) hAB
  have hbc : 0<orient o b' c' := by
    show 0<orient o (ray2 o b l) (ray2 o c r)
    rw [triangle_orientation]; exact Rat.mul_pos (Rat.mul_pos hl hr) hBC
  have hop : Opposite o b' a' c' := by
    have hsym : orient o b' a'= -orient o a' b' := by unfold orient; grind
    exact Or.inr ⟨by grind,hbc⟩
  have vscale : FanCone.signedVolume ⟨O,A',B'⟩ C' = k*l*r*FanCone.signedVolume ⟨O,A,B⟩ C := by
    unfold A' B' C' ray3 FanCone.signedVolume FanCone.triple dot3 cross3 sub3; grind
  have vv : FanCone.signedVolume ⟨O,A',B'⟩ C'≠0 := by
    rw [vscale]
    have hp := Rat.mul_pos (Rat.mul_pos hk hl) hr
    intro he
    exact hvol ((Rat.mul_eq_zero.mp he).resolve_left (by grind))
  have ra := rescale o a b O A B k l h1
  have rb := rescale o b c O B C l r h2
  have hd := TrihedralFan.opening_chord_strict o a' b' c' O A' B' C' ra rb vv hop
  have transl (U V : Q3) : sub3 (ray3 O U (coefficient n O U)) (ray3 O V (coefficient n O V)) =
      sub3 (CrossSection.sectionRay n O U) (CrossSection.sectionRay n O V) := by
    unfold ray3 coefficient CrossSection.sectionRay sub3 scale3
    congr 1 <;> grind
  have ba := MaskPermutation.develops_corners _ _ ra 1 2
  have bc := MaskPermutation.develops_corners _ _ rb 2 1
  change sq (sub a' b')=embed (sq3 (sub3 A' B')) at ba
  change sq (sub c' b')=embed (sq3 (sub3 C' B')) at bc
  simp only [embed_self] at ba bc
  have h₁ : 0<orient b' c' o := by unfold orient at hbc ⊢; grind
  have h₂ : 0<orient b' o a' := by unfold orient at hab ⊢; grind
  refine ⟨h₁,h₂,TriangleAngles.base_angles_grow o a' b' c' _ _ _ href h₁ h₂ ?_ ?_ ?_⟩
  · change sq (sub a' b')=sq (sub (SectionPolygon.chart swap n O A) (SectionPolygon.chart swap n O B))
    rw [SectionPolygon.chart_chord swap n O A B hn hA hB,←transl A B]
    exact ba
  · change sq (sub c' b')=sq (sub (SectionPolygon.chart swap n O C) (SectionPolygon.chart swap n O B))
    rw [SectionPolygon.chart_chord swap n O C B hn hC hB,←transl C B]
    exact bc
  · change sq (sub (SectionPolygon.chart swap n O A) (SectionPolygon.chart swap n O C)) < sq (sub a' c')
    rw [SectionPolygon.chart_chord swap n O A C hn hA hC,←transl A C]
    exact hd

end ConvexUnfolding.SectionJ.SectionMetric

#print axioms ConvexUnfolding.SectionJ.SectionMetric.developed_section_base
