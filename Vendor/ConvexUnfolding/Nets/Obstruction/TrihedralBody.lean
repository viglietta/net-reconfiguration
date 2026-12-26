module

public import ConvexUnfolding.Nets.Obstruction.TrihedralFan
public import ConvexUnfolding.Input.HullEdgeIncidence
public import ConvexUnfolding.Input.BinaryHullCompleteness

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The strict spatial test for trihedral fans on validated target bodies

The hull scan excludes every fourth vertex from the plane of a facet. This
discharges the trihedral Gram test for any reordering of that facet and
any other physical vertex in the actual target encoding.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TrihedralFan

open ConvexUnfolding.SectionI.Strong

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.BinaryTarget ConvexUnfolding.RationalArea

private def volumeAt (s : SpatialTriangle) (w : Q3) : Rat :=
  dot3 (cross3 (sub3 s.b s.a) (sub3 s.c s.a)) (sub3 w s.a)

private theorem reordered_nonzero (p : Order) (s : SpatialTriangle) (w : Q3) (h : volumeAt s w≠0) :
    volumeAt (spatial p s) w≠0 := by
  intro h0
  apply h
  cases p <;> simp [volumeAt,spatial,spatialCorner,Order.first,Order.second,Order.third,
    dot3,cross3,sub3] at h0 ⊢ <;> grind

/-- Read the nonzero triple product from the existing mesh validator. -/
theorem validated_facet_noncoplanar (d : Data) (m : Mesh) (hm : meshFromData d=some m)
    (f : Nat) (hf : f<m.faces.length) (p : Order) (w : Q3) (hw : w∈points d)
    (hout : ∀ k : Fin 3, w≠spatialCorner (faceAt m f).triangle k) :
    let s := spatial p (faceAt m f).triangle
    dot3 (cross3 (sub3 s.b s.a) (sub3 s.c s.a)) (sub3 w s.a)≠0 := by
  apply reordered_nonzero p
  obtain ⟨hhull,hfaces,_,_⟩ := HullEdgeIncidence.meshFromData_decomposition d m hm
  have hf' : f<d.faces.length := by simpa only [hfaces,List.length_map] using hf
  let F := d.faces[f]
  have hl : F.label∈faceLabels d := List.mem_map.mpr ⟨F,List.getElem_mem hf',rfl⟩
  have hfacet : faceAt m f=spatialFace (points d) F := by
    show m.faces.getD f defaultFace=_
    rw [hfaces,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hf']
    rfl
  rw [hfacet] at hout ⊢
  intro hzero
  have hs := (List.all_eq_true.mp (hullFacets_all_supports _ _ hhull)) F.label hl
  rcases strictSupport_zero_only (points d) F.label hs w hw hzero with h|h|h
  · exact hout 0 h
  · exact hout 1 h
  · exact hout 2 h

/-- Real target-facet version, with the spatial noncoplanarity discharged. -/
theorem labelled_trihedral_fan_rays (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (f : Nat) (hf : f<m.faces.length) (p : Order) (w : Q3) (hw : w∈points data)
    (hout : ∀ k : Fin 3, w≠spatialCorner (faceAt m f).triangle k)
    (o a b c d : Point Rat)
    (h1 : Develops (⟨o,a,b⟩ : Triangle Rat) (spatial p (faceAt m f).triangle))
    (h2 : let s := spatial p (faceAt m f).triangle
      Develops (⟨o,b,c⟩ : Triangle Rat) ⟨s.a,s.c,w⟩)
    (h3 : let s := spatial p (faceAt m f).triangle
      Develops (⟨o,c,d⟩ : Triangle Rat) ⟨s.a,w,s.b⟩)
    (hop : Opposite o b a c) (hop' : Opposite o c b d) :
    VertexRays.RaysApart o a c ∧ VertexRays.RaysApart o a d ∧
      VertexRays.RaysApart o b c ∧ VertexRays.RaysApart o b d :=
  trihedral_fan_rays o a b c d _ _ _ w h1 h2 h3
    (validated_facet_noncoplanar data m hm f hf p w hw hout) hop hop'

/-- Weak and strong terminal-pair conditions for a trihedral fan on a
validated body, directly in any opposite-sided physical unfolding. -/
theorem labelled_trihedral_contacts (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (f : Nat) (hf : f<m.faces.length) (p : Order) (w : Q3) (hw : w∈points data)
    (hout : ∀ k : Fin 3, w≠spatialCorner (faceAt m f).triangle k)
    (o a b c d : Point Rat)
    (h1 : Develops (⟨o,a,b⟩ : Triangle Rat) (spatial p (faceAt m f).triangle))
    (h2 : let s := spatial p (faceAt m f).triangle
      Develops (⟨o,b,c⟩ : Triangle Rat) ⟨s.a,s.c,w⟩)
    (h3 : let s := spatial p (faceAt m f).triangle
      Develops (⟨o,c,d⟩ : Triangle Rat) ⟨s.a,w,s.b⟩)
    (hop : Opposite o b a c) (hop' : Opposite o c b d)
    (mark : Fin 3 → Bool) (hm0 : mark 0=true) :
    InteriorsDisjoint (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ ∧
    ClosedContact.ContactGlued (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ mark :=
  trihedral_disjoint_and_contact o a b c d _ _ _ w h1 h2 h3
    (validated_facet_noncoplanar data m hm f hf p w hw hout) hop hop' mark hm0

end ConvexUnfolding.SectionJ.TrihedralFan

#print axioms ConvexUnfolding.SectionJ.TrihedralFan.labelled_trihedral_fan_rays

#print axioms ConvexUnfolding.SectionJ.TrihedralFan.labelled_trihedral_contacts
