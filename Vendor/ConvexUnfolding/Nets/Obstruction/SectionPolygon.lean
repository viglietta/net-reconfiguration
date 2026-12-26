module

public import ConvexUnfolding.Nets.Obstruction.CrossSection
public import ConvexUnfolding.Nets.Obstruction.ValidatedFanCone

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strict supporting edges in the planar section of an actual vertex cone

The unit-height slice is flattened by the rational Householder isometry.
A product of two planar edge orientations is the corresponding product
of spatial triple products, with a positive rescaling at each ray.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.SectionPolygon

open ConvexUnfolding.RationalArea ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SpatialDevelopmentCertificate

private theorem normal_to_axis (n : Q3) (hn : sq3 n=1) : flatten3 n n=axis3 := by
  unfold flatten3
  split
  next h =>
    obtain ⟨hx,hy⟩ := unit_last_one n hn h
    cases n
    unfold axis3
    congr
  next h =>
    have hden := householder_denominator n hn h
    have eqn : 2*dot3 (sub3 n axis3) n=sq3 (sub3 n axis3) := by
      unfold sq3 dot3 at hn
      unfold sq3 dot3 sub3 axis3
      grind
    unfold reflect3
    have scale : 2*dot3 (sub3 n axis3) n/sq3 (sub3 n axis3)=1 := by
      rw [eqn,Rat.div_def]
      exact Rat.mul_inv_cancel _ hden
    rw [scale]
    unfold sub3 scale3 axis3
    congr 1 <;> grind

private theorem height_flat (n v : Q3) (hn : sq3 n=1) : (flatten3 n v).z=dot3 n v := by
  have h := flatten3_dot n n v hn
  rw [normal_to_axis n hn] at h
  unfold axis3 dot3 at h
  unfold dot3
  grind

def plane (n v : Q3) : Point Rat := ((flatten3 n v).x,(flatten3 n v).y)

def point (n O v : Q3) : Point Rat := plane n (CrossSection.sectionRay n O v)

/-- The section uses the metric scale of the target space. -/
theorem point_chord (n O A B : Q3) (hn : sq3 n=1)
    (hA : 0<dot3 n (sub3 A O)) (hB : 0<dot3 n (sub3 B O)) :
    PlaneRigidity.sq (PlaneRigidity.sub (point n O A) (point n O B)) =
      sq3 (sub3 (CrossSection.sectionRay n O A) (CrossSection.sectionRay n O B)) := by
  let a := CrossSection.sectionRay n O A
  let b := CrossSection.sectionRay n O B
  have az : (flatten3 n a).z=1 := (height_flat n a hn).trans (CrossSection.section_height n O A hA)
  have bz : (flatten3 n b).z=1 := (height_flat n b hn).trans (CrossSection.section_height n O B hB)
  have haa := flatten3_dot n a a hn
  have hbb := flatten3_dot n b b hn
  have hab := flatten3_dot n a b hn
  change PlaneRigidity.sq (PlaneRigidity.sub (plane n a) (plane n b))=sq3 (sub3 a b)
  rw [sq3_sub]
  unfold dot3 at haa hbb hab
  unfold sq3 dot3
  unfold plane PlaneRigidity.sq PlaneRigidity.dot PlaneRigidity.sub
  rw [az] at haa
  rw [bz] at hbb
  rw [az,bz] at hab
  grind

/-- Swapping the section coordinates changes the orientation while retaining
all squared chord lengths. -/
def chart (swap : Bool) (n O v : Q3) : Point Rat :=
  if swap then ((point n O v).2,(point n O v).1) else point n O v

theorem chart_chord (swap : Bool) (n O A B : Q3) (hn : sq3 n=1)
    (hA : 0<dot3 n (sub3 A O)) (hB : 0<dot3 n (sub3 B O)) :
    PlaneRigidity.sq (PlaneRigidity.sub (chart swap n O A) (chart swap n O B)) =
      sq3 (sub3 (CrossSection.sectionRay n O A) (CrossSection.sectionRay n O B)) := by
  rw [←point_chord n O A B hn hA hB]
  cases swap
  · rfl
  · unfold chart PlaneRigidity.sq PlaneRigidity.dot PlaneRigidity.sub
    dsimp only
    grind

theorem chart_orientation (n O A B C : Q3) :
    orient (chart true n O A) (chart true n O B) (chart true n O C) =
      -orient (point n O A) (point n O B) (point n O C) := by
  unfold chart orient
  grind

private theorem mixed_gram (a b y z : Q3) :
    FanCone.triple a b y*FanCone.triple a b z =
      sq3 a*sq3 b*dot3 y z+dot3 a b*dot3 b z*dot3 y a+dot3 a z*dot3 b a*dot3 y b
      -dot3 a z*sq3 b*dot3 y a-dot3 a b*dot3 b a*dot3 y z-sq3 a*dot3 b z*dot3 y b := by
  unfold sq3 FanCone.triple dot3 cross3
  grind

private theorem product_flat (n a b y z : Q3) (hn : sq3 n=1) :
    FanCone.triple (flatten3 n a) (flatten3 n b) (flatten3 n y) *
      FanCone.triple (flatten3 n a) (flatten3 n b) (flatten3 n z) = FanCone.triple a b y * FanCone.triple a b z := by
  rw [mixed_gram,mixed_gram a]
  simp only [sq3,flatten3_dot n _ _ hn]

private theorem plane_volume (n a b c : Q3) (hn : sq3 n=1)
    (ha : dot3 n a=1) (hb : dot3 n b=1) (hc : dot3 n c=1) :
    orient (plane n a) (plane n b) (plane n c)=FanCone.triple (flatten3 n a) (flatten3 n b) (flatten3 n c) := by
  unfold plane orient FanCone.triple dot3 cross3
  rw [height_flat _ _ hn,height_flat _ _ hn,height_flat _ _ hn,ha,hb,hc]
  grind

private theorem scale_volume (a b c : Q3) (p q r : Rat) :
    FanCone.triple (scale3 p a) (scale3 q b) (scale3 r c)=p*q*r*FanCone.triple a b c := by
  unfold FanCone.triple dot3 cross3 scale3
  grind

/-- A support-side test for the literal planar section edge between two
rays, using the four actual vertices of the spatial body. -/
theorem supported_edge (n O A B Y Z : Q3) (hn : sq3 n=1)
    (hA : 0<dot3 n (sub3 A O)) (hB : 0<dot3 n (sub3 B O))
    (hY : 0<dot3 n (sub3 Y O)) (hZ : 0<dot3 n (sub3 Z O))
    (hs : 0<FanCone.signedVolume ⟨O,A,B⟩ Y*FanCone.signedVolume ⟨O,A,B⟩ Z) :
    0<orient (point n O A) (point n O B) (point n O Y) * orient (point n O A) (point n O B) (point n O Z) := by
  unfold point
  rw [plane_volume _ _ _ _ hn (CrossSection.section_height _ _ _ hA) (CrossSection.section_height _ _ _ hB)
    (CrossSection.section_height _ _ _ hY),plane_volume _ _ _ _ hn (CrossSection.section_height _ _ _ hA)
    (CrossSection.section_height _ _ _ hB) (CrossSection.section_height _ _ _ hZ),product_flat _ _ _ _ _ hn]
  unfold CrossSection.sectionRay
  rw [scale_volume,scale_volume]
  have hab := Rat.mul_pos (Rat.inv_pos.mpr hA) (Rat.inv_pos.mpr hB)
  have hleft := Rat.mul_pos hab (Rat.inv_pos.mpr hY)
  have hright := Rat.mul_pos hab (Rat.inv_pos.mpr hZ)
  have ht := Rat.mul_pos (Rat.mul_pos hleft hright) hs
  unfold FanCone.signedVolume at ht
  grind

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.BinaryTarget

/-- One common section for all facets incident to the specified actual
mesh vertex. Every projected edge has all other listed, nonfacet vertices
strictly on one side, with no orientation convention for the stored face. -/
theorem target_edges (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (root : Nat) (hroot : root<m.faces.length) (i : Fin 3) :
    let O := spatialCorner (faceAt m root).triangle i
    ∃n : Q3, sq3 n=1 ∧ (∀v, v∈points data → v≠O → 0<dot3 n (sub3 v O)) ∧
      ∀f, ∀(_ : f<m.faces.length), ∀p : Order,
        let t := spatial p (faceAt m f).triangle
        t.a=O → ∀y z, y∈points data → z∈points data →
          (∀k : Fin 3, y≠spatialCorner (faceAt m f).triangle k) →
          (∀k : Fin 3, z≠spatialCorner (faceAt m f).triangle k) →
          0<orient (point n O t.b) (point n O t.c) (point n O y) *
            orient (point n O t.b) (point n O t.c) (point n O z) := by
  let O := spatialCorner (faceAt m root).triangle i
  obtain ⟨n,hn,hh⟩ := CrossSection.target_section data m hm root hroot i
  have pos (v : Q3) (hv : v∈points data) (h : v≠O) : 0<dot3 n (sub3 v O) := (hh v hv h).1
  refine ⟨n,hn,pos,?_⟩
  intro f hf p
  let t := spatial p (faceAt m f).triangle
  dsimp only
  intro ho y z hy hz hny hnz
  change t.a=O at ho
  have hs : 0<FanCone.signedVolume t y*FanCone.signedVolume t z :=
    FanCone.strict_common_side data m hm f hf p y z hy hz hny hnz
  have hbs : t.b≠O ∧ t.c≠O := by
    have hv : FanCone.signedVolume t y≠0 := by intro e; rw [e] at hs; grind
    constructor <;> intro h <;> apply hv <;>
      unfold FanCone.signedVolume FanCone.triple dot3 cross3 sub3 <;> rw [h,ho] <;> grind
  have hyO : y≠O := by rw [←ho]; exact hny p.first
  have hzO : z≠O := by rw [←ho]; exact hnz p.first
  have hsr : 0<FanCone.signedVolume ⟨O,t.b,t.c⟩ y*FanCone.signedVolume ⟨O,t.b,t.c⟩ z := by
    rw [←ho]
    exact hs
  exact supported_edge n O t.b t.c y z hn
    (pos _ (CrossSection.corner_in_points data m hm f hf p.second) hbs.1)
    (pos _ (CrossSection.corner_in_points data m hm f hf p.third) hbs.2)
    (pos y hy hyO) (pos z hz hzO) hsr

end ConvexUnfolding.SectionJ.SectionPolygon

#print axioms ConvexUnfolding.SectionJ.SectionPolygon.supported_edge

#print axioms ConvexUnfolding.SectionJ.SectionPolygon.target_edges
