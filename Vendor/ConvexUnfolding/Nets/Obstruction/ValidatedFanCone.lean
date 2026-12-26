module

public import ConvexUnfolding.Nets.Obstruction.TrihedralBody

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A trihedral cone enclosing three consecutive physical facets

The support signs at the three planes of a fan determine the signs of
the Cramer coefficients of its fourth nonapex ray. These coordinates
express both outer rays as positive combinations with a common virtual
ray. All data are taken over the rational coordinates of the stored body.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.FanCone

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.BinaryTarget ConvexUnfolding.RationalArea

def triple (a b c : Q3) : Rat := dot3 (cross3 a b) c

def signedVolume (s : SpatialTriangle) (w : Q3) : Rat :=
  triple (sub3 s.b s.a) (sub3 s.c s.a) (sub3 w s.a)

private theorem permuted_volume (p : Order) (s : SpatialTriangle) (w : Q3) :
    signedVolume (spatial p s) w =
      (match p with | .abc | .bca | .cab => (1 : Rat) | _ => -1) * signedVolume s w := by
  cases p <;> simp [signedVolume,spatial,spatialCorner,Order.first,Order.second,Order.third,
    triple,dot3,cross3,sub3] <;> grind

/-- Any two listed points outside the same validated triangle lie on
the same strictly open side, for every stored-face corner ordering. -/
theorem strict_common_side (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (f : Nat) (hf : f<m.faces.length) (p : Order) (v w : Q3) (hv : v∈points data)
    (hw : w∈points data)
    (hnv : ∀ k : Fin 3, v≠spatialCorner (faceAt m f).triangle k)
    (hnw : ∀ k : Fin 3, w≠spatialCorner (faceAt m f).triangle k) :
    let s := spatial p (faceAt m f).triangle
    0 < signedVolume s v * signedVolume s w := by
  have hnv' := TrihedralFan.validated_facet_noncoplanar data m hm f hf .abc v hv hnv
  have hnw' := TrihedralFan.validated_facet_noncoplanar data m hm f hf .abc w hw hnw
  change signedVolume (faceAt m f).triangle v≠0 at hnv'
  change signedVolume (faceAt m f).triangle w≠0 at hnw'
  have hr : 0 < signedVolume (faceAt m f).triangle v * signedVolume (faceAt m f).triangle w := by
    obtain ⟨hh,hfaces,_,_⟩ := HullEdgeIncidence.meshFromData_decomposition data m hm
    have hf' : f<data.faces.length := by simpa only [hfaces,List.length_map] using hf
    let F := data.faces[f]
    have hl : F.label∈faceLabels data := List.mem_map.mpr ⟨F,List.getElem_mem hf',rfl⟩
    have hfacet : faceAt m f=spatialFace (points data) F := by
      show m.faces.getD f defaultFace=_
      rw [hfaces,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hf']
      rfl
    rw [hfacet] at hnv' hnw' ⊢
    have hs := ((hullFacets_membership _ _ hh F.label).mp hl).2
    simp only [supporting,Bool.and_eq_true,Bool.or_eq_true] at hs
    rcases hs.2 with h|h
    · have hv0 := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
      have hw0 := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨w,hw,rfl⟩))
      change 0≤signedVolume (spatialFace (points data) F).triangle v at hv0
      change 0≤signedVolume (spatialFace (points data) F).triangle w at hw0
      exact Rat.mul_pos (by grind) (by grind)
    · have hv0 := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨v,hv,rfl⟩))
      have hw0 := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨w,hw,rfl⟩))
      change signedVolume (spatialFace (points data) F).triangle v≤0 at hv0
      change signedVolume (spatialFace (points data) F).triangle w≤0 at hw0
      have hp := Rat.mul_pos (show 0 < -signedVolume (spatialFace (points data) F).triangle v by grind)
        (show 0 < -signedVolume (spatialFace (points data) F).triangle w by grind)
      grind
  dsimp only
  rw [permuted_volume,permuted_volume]
  cases p <;> grind

private theorem cramer (a b c d : Q3) :
    let t := triple a b c
    let u := triple d b c
    let v := triple a d c
    let w := triple a b d
    t*d.x = u*a.x+v*b.x+w*c.x ∧ t*d.y = u*a.y+v*b.y+w*c.y ∧
      t*d.z = u*a.z+v*b.z+w*c.z := by
  dsimp only
  unfold triple dot3 cross3
  grind

/-- The three strict supporting-plane tests imply the signs of the
actual coordinates of the last ray in the first three rays' basis.
The common virtual ray is then obtained by subtracting a positive
multiple of the first retained hinge direction from the first outer ray. -/
theorem fan_coefficients (a b c d : Q3)
    (hab : 0<triple a b c * triple a b d) (hbc : 0<triple b c a * triple b c d)
    (hcd : 0<triple c d a * triple c d b) :
    ∃ α β γ : Rat, 0<α ∧ β<0 ∧ 0<γ ∧
      d.x=α*a.x+β*b.x+γ*c.x ∧ d.y=α*a.y+β*b.y+γ*c.y ∧
      d.z=α*a.z+β*b.z+γ*c.z := by
  have cyc (u v w : Q3) : triple u v w=triple v w u := by unfold triple dot3 cross3; grind
  have skew (u v w : Q3) : triple u v w = -triple v u w := by unfold triple dot3 cross3; grind
  let t := triple a b c
  let u := triple d b c
  let v := triple a d c
  let w := triple a b d
  have hu : 0<t*u := by rw [←cyc a b c,←cyc d b c] at hbc; exact hbc
  have hw : 0<t*w := hab
  have hvu : 0<(-v)*u := by rw [cyc c d a,skew d a c,cyc c d b] at hcd; exact hcd
  have ht : t≠0 := by intro h; rw [h] at hu; grind
  have hts : 0<t*t := by
    have hp := rational_square_nonneg t
    have hz : t*t≠0 := fun h => ht ((Rat.mul_eq_zero.mp h).elim id id)
    grind
  have hvs : t*v<0 := by
    by_cases h : 0<t
    · have h' : 0<u := by
        apply Classical.byContradiction; intro hn
        have := Rat.mul_nonneg (Rat.le_of_lt h) (show 0≤ -u by grind); grind
      have hh : v<0 := by
        apply Classical.byContradiction; intro hn
        have := Rat.mul_nonneg (show 0≤v by grind) (Rat.le_of_lt h'); grind
      have := Rat.mul_pos h (show 0< -v by grind); grind
    · have h' : u<0 := by
        apply Classical.byContradiction; intro hn
        have := Rat.mul_nonneg (show 0≤ -t by grind) (show 0≤u by grind); grind
      have hh : 0<v := by
        apply Classical.byContradiction; intro hn
        have := Rat.mul_nonneg (show 0≤ -v by grind) (show 0≤ -u by grind); grind
      have := Rat.mul_pos (show 0< -t by grind) hh; grind
  let α := t*u/(t*t)
  let β := t*v/(t*t)
  let γ := t*w/(t*t)
  have hα : 0<α := TriangleSemantics.positive_division hu hts
  have hβ : β<0 := by
    have h := TriangleSemantics.positive_division (show 0< -(t*v) by grind) hts
    unfold β
    simp only [Rat.div_def] at h ⊢
    grind
  have hγ : 0<γ := TriangleSemantics.positive_division hw hts
  obtain ⟨hx,hy,hz⟩ := cramer a b c d
  change t*d.x=u*a.x+v*b.x+w*c.x at hx
  change t*d.y=u*a.y+v*b.y+w*c.y at hy
  change t*d.z=u*a.z+v*b.z+w*c.z at hz
  have inv := Rat.mul_inv_cancel _ (show t*t≠0 by grind)
  refine ⟨α,β,γ,hα,hβ,hγ,?_⟩
  unfold α β γ
  simp only [Rat.div_def]
  grind

end ConvexUnfolding.SectionJ.FanCone

#print axioms ConvexUnfolding.SectionJ.FanCone.strict_common_side
#print axioms ConvexUnfolding.SectionJ.FanCone.fan_coefficients
