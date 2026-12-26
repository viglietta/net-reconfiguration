module

public import ConvexUnfolding.Input.ExtremeSeparation
public import ConvexUnfolding.Input.HullEdgeIncidence

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A rational planar cross-section through every ray of a target vertex

A rational strict exposing normal follows from ordinary extreme-point
separation. A rational tangent perturbation of a supporting unit normal
gives a strict unit normal, so the section can use the original rational
isometric plane representation.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.CrossSection

open ConvexUnfolding.RationalArea ConvexUnfolding.BinaryTarget ConvexUnfolding.HullVertices
open ConvexUnfolding.RationalTriangleTransfer ConvexUnfolding.SupportingFaces
open ConvexUnfolding.RationalTreeDevelopment (embed_self)
open ConvexUnfolding.MaskAdapter ConvexUnfolding.SpatialDevelopmentCertificate

/-- Strictly positive height on every other listed ray out of a validated
apex. Both the functional and its values are rational. -/
theorem strict_height (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (O : Q3) (hO : O∈points data) :
    ∃w : Q3, ∀v, v∈points data → v≠O → 0<dot3 w (sub3 v O) := by
  let vs := points data
  have scan := (HullEdgeIncidence.meshFromData_decomposition data m hm).1
  have he := hullFacets_listed_extreme (K:=Rat) vs _ scan O hO
  have hs : VertexSet (K:=Rat) vs=(fun q => q∈supportVertices vs) := by
    funext p
    apply propext
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa [lift3,embed_self] using hq
    · intro hp
      exact ⟨p,hp,by cases p; simp [lift3,embed_self]⟩
  change ExtremeHull.Extreme (SupportingFaces.Hull (VertexSet vs)) (liftQ (K:=Rat) O) at he
  rw [hs] at he
  have hp : liftQ (K:=Rat) O=supportPoint O := by simp [liftQ,lift3,supportPoint,embed_self]
  rw [hp] at he
  obtain ⟨n,hn⟩ := ExtremeSeparation.extreme_strict_support _ _ he
  refine ⟨⟨-n.x,-n.y,-n.z⟩,?_⟩
  intro v hv hne
  have hv' : supportPoint v∈supportVertices vs := List.mem_map.mpr ⟨v,hv,rfl⟩
  have hx := hn (supportPoint v) hv' (fun h => hne (supportPoint_injective _ _ h))
  unfold dot supportPoint at hx
  unfold dot3 sub3
  grind

private def tangent (u w : Q3) : Q3 := sub3 w (scale3 (dot3 w u) u)

private def lifted (u d : Q3) (k : Rat) : Q3 :=
  ⟨(k*k-sq3 d)*u.x+2*k*d.x,(k*k-sq3 d)*u.y+2*k*d.y,(k*k-sq3 d)*u.z+2*k*d.z⟩

private theorem sq_nonneg (v : Q3) : 0≤sq3 v :=
  Rat.add_nonneg (Rat.add_nonneg (rational_square_nonneg _) (rational_square_nonneg _)) (rational_square_nonneg _)

private theorem square_lifted (u d : Q3) (k : Rat) (hu : sq3 u=1) (hd : dot3 u d=0) :
    sq3 (lifted u d k)=(k*k+sq3 d)*(k*k+sq3 d) := by
  have e (a b : Rat) : sq3 ⟨a*u.x+b*d.x,a*u.y+b*d.y,a*u.z+b*d.z⟩ =
      a*a*sq3 u+2*a*b*dot3 u d+b*b*sq3 d := by unfold sq3 dot3; grind
  unfold lifted
  rw [e,hu,hd]
  grind

/-- Replace a weak rational unit support and a strict rational support by
a single strict rational unit support. -/
theorem unit_refinement (u w : Q3) (hu : sq3 u=1) :
    ∃n : Q3, sq3 n=1 ∧ ∀r : Q3, 0≤dot3 u r → 0<dot3 w r → 0<dot3 n r := by
  let d := tangent u w
  let v := dot3 w u
  let k := 2+sq3 d+2*(v*v+1)
  have hnu : dot3 u d=0 := by
    change dot3 u (tangent u w)=0
    unfold tangent dot3 scale3 sub3
    unfold sq3 dot3 at hu
    grind
  have hD := sq_nonneg d
  have hv : 0≤v*v+1 := by have := rational_square_nonneg v; grind
  have hv' : v≤v*v+1 := by have := rational_square_nonneg (v-1); have := rational_square_nonneg v; grind
  have hk : 1≤k := by unfold k; grind
  have hkc : 2+sq3 d≤k-2*v := by unfold k; grind
  have hcoef : 0≤k*k-sq3 d-2*k*v := by
    have hp := Rat.mul_nonneg (show 0≤k-1 by grind) (show 0≤k-2*v by grind)
    grind
  let den := k*k+sq3 d
  have hd : 0<den := by
    have hp := Rat.mul_pos (show 0<k by grind) (show 0<k by grind)
    unfold den; grind
  have inv : den*den⁻¹=1 := Rat.mul_inv_cancel _ (by grind)
  have hinv : 0<den⁻¹ := Rat.inv_pos.mpr hd
  have hh : sq3 (lifted u d k)=den*den := square_lifted _ _ _ hu hnu
  refine ⟨scale3 den⁻¹ (lifted u d k),?_,?_⟩
  · have e (a : Rat) (x : Q3) : sq3 (scale3 a x)=a*a*sq3 x := by unfold sq3 dot3 scale3; grind
    rw [e,hh]
    grind
  · intro r hr hr'
    have e (a : Rat) (x : Q3) : dot3 (scale3 a x) r = a*dot3 x r := by unfold dot3 scale3; grind
    have eq1 : dot3 (lifted u d k) r = (k*k-sq3 d)*dot3 u r+2*k*dot3 d r := by
      unfold lifted dot3
      grind
    have eq2 : dot3 d r=dot3 w r-v*dot3 u r := by unfold d tangent v dot3 sub3 scale3; grind
    rw [e,eq1,eq2]
    have h1 := Rat.mul_nonneg hcoef hr
    have h2 := Rat.mul_pos (show 0<2*k by grind) hr'
    exact Rat.mul_pos hinv (by grind)

/-- The point of the unit-height section on a given spatial ray. -/
def sectionRay (n O v : Q3) : Q3 := scale3 (dot3 n (sub3 v O))⁻¹ (sub3 v O)

theorem section_height (n O v : Q3) (h : 0<dot3 n (sub3 v O)) : dot3 n (sectionRay n O v)=1 := by
  have e (k : Rat) (x : Q3) : dot3 n (scale3 k x)=k*dot3 n x := by unfold dot3 scale3; grind
  rw [sectionRay,e]
  exact Rat.inv_mul_cancel _ (by grind)


private theorem facet_section_unit (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (f : Nat) (hf : f<m.faces.length) (i : Fin 3) :
    let O := ConnectedDevelopment.spatialCorner (faceAt m f).triangle i
    O∈points data ∧ ∃u : Q3, sq3 u=1 ∧ ∀v, v∈points data → 0≤dot3 u (sub3 v O) := by
  obtain ⟨hh,hfaces,_,hv⟩ := HullEdgeIncidence.meshFromData_decomposition data m hm
  have hf' : f<data.faces.length := by simpa only [hfaces,List.length_map] using hf
  let F := data.faces[f]
  let s := (faceAt m f).triangle
  let O := ConnectedDevelopment.spatialCorner s i
  let δ := (faceAt m f).area
  let n := rationalNormal (sideU s) (sideV s) δ
  have ha := (hv.2.1 f hf).2
  have hd : 0<δ := (hv.2.1 f hf).1
  have hn : sq3 n=1 := rationalNormal_unit _ _ _ ha.1 ha.2
  have hbase : dot3 n (sub3 O s.a)=0 := by
    rcases MaskPermutation.fin3_cases i with rfl|rfl|rfl
    · change dot3 n (sub3 s.a s.a)=0
      unfold dot3 sub3; grind
    · exact rationalNormal_left _ _ _
    · exact rationalNormal_right _ _ _
  have hdiff (v : Q3) : dot3 n (sub3 v O)=dot3 n (sub3 v s.a) := by
    unfold dot3 sub3 at hbase ⊢
    grind
  have hfacet : faceAt m f=spatialFace (points data) F := by
    show m.faces.getD f defaultFace=_
    rw [hfaces,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hf']
    rfl
  have hl : F.label∈faceLabels data := List.mem_map.mpr ⟨F,List.getElem_mem hf',rfl⟩
  have hmem := (hullFacets_membership _ _ hh F.label).mp hl
  have hi := (mem_candidates _ _).mp hmem.1
  have hO : O∈points data := by
    unfold O s
    rw [hfacet]
    rcases MaskPermutation.fin3_cases i with rfl|rfl|rfl
    · exact pointAt_mem _ F.label.a (by omega)
    · exact pointAt_mem _ F.label.b (by omega)
    · exact pointAt_mem _ F.label.c (by omega)
  refine ⟨hO,?_⟩
  have hs := hmem.2
  simp only [supporting,Bool.and_eq_true,Bool.or_eq_true] at hs
  have eqn (v : Q3) : dot3 n (sub3 v O)= (1/δ)*dot3 (normal (points data) F.label)
      (sub3 v (pointAt (points data) F.label.a)) := by
    rw [hdiff]
    unfold n rationalNormal
    have e (a : Rat) (x y : Q3) : dot3 (scale3 a x) y=a*dot3 x y := by unfold dot3 scale3; grind
    rw [e]
    unfold s
    rw [hfacet]
    rfl
  have hk : 0<1/δ := TriangleSemantics.positive_division (by decide) hd
  rcases hs.2 with h|h
  · refine ⟨n,hn,?_⟩
    intro v hv'
    have hp := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨v,hv',rfl⟩))
    rw [eqn]
    exact Rat.mul_nonneg (Rat.le_of_lt hk) hp
  · refine ⟨scale3 (-1) n,?_,?_⟩
    · unfold scale3 sq3 dot3 at hn ⊢; grind
    · intro v hv'
      have hp := of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_map.mpr ⟨v,hv',rfl⟩))
      have e : dot3 (scale3 (-1) n) (sub3 v O)= -dot3 n (sub3 v O) := by unfold dot3 scale3; grind
      rw [e,eqn]
      have := Rat.mul_nonneg (Rat.le_of_lt hk)
        (show 0≤ -dot3 (normal (points data) F.label) (sub3 v (pointAt (points data) F.label.a)) by grind)
      grind

theorem corner_in_points (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (f : Nat) (hf : f<m.faces.length) (i : Fin 3) :
    ConnectedDevelopment.spatialCorner (faceAt m f).triangle i∈points data :=
  (facet_section_unit data m hm f hf i).1

/-- Every actual mesh corner has one rational unit cutting direction
strictly positive on all other listed vertex rays. -/
theorem target_section (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (f : Nat) (hf : f<m.faces.length) (i : Fin 3) :
    let O := ConnectedDevelopment.spatialCorner (faceAt m f).triangle i
    ∃n : Q3, sq3 n=1 ∧ ∀v, v∈points data → v≠O →
      0<dot3 n (sub3 v O) ∧ dot3 n (sectionRay n O v)=1 := by
  let O := ConnectedDevelopment.spatialCorner (faceAt m f).triangle i
  obtain ⟨hO,u,hu,hweak⟩ := facet_section_unit data m hm f hf i
  obtain ⟨w,hstrict⟩ := strict_height data m hm O hO
  obtain ⟨n,hn,hit⟩ := unit_refinement u w hu
  refine ⟨n,hn,?_⟩
  intro v hv hne
  have hp := hit (sub3 v O) (hweak v hv) (hstrict v hv hne)
  exact ⟨hp,section_height n O v hp⟩

end ConvexUnfolding.SectionJ.CrossSection

#print axioms ConvexUnfolding.SectionJ.CrossSection.strict_height
#print axioms ConvexUnfolding.SectionJ.CrossSection.unit_refinement

#print axioms ConvexUnfolding.SectionJ.CrossSection.target_section
