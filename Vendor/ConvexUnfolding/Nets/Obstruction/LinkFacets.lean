module

public import ConvexUnfolding.Nets.Validation.StrictHull
public import ConvexUnfolding.Nets.TheoremT.Mirror
public import ConvexUnfolding.Nets.Strong.BodyFacets

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Ordered, positively developed triangles of an actual labelled vertex link
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.LinkFacets

open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.BinaryTarget
open ConvexUnfolding.RationalArea ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.Strong
open ConvexUnfolding.SectionI.Val (sort3)
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity

theorem sorted_order (vs : List Q3) (a b c : Nat) : ∃p : Order,
    spatial p (HullEdgeIncidence.labelTriangle vs (sort3 a b c)) =
      ⟨pointAt vs a,pointAt vs b,pointAt vs c⟩ := by
  unfold sort3
  by_cases h1 : a≤b <;> by_cases h2 : b≤c <;> by_cases h3 : a≤c <;>
    simp only [h1,h2,h3,↓reduceIte] <;> first
      | exact ⟨.abc,rfl⟩ | exact ⟨.acb,rfl⟩ | exact ⟨.bac,rfl⟩ | exact ⟨.bca,rfl⟩
      | exact ⟨.cab,rfl⟩ | exact ⟨.cba,rfl⟩

theorem ordered_face_at (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (f a b c : Nat) (hf : f<m.faces.length)
    (el : (faceLabels data).getD f ⟨0,0,0⟩ = sort3 a b c) :
    ∃p : Order, spatial p (faceAt m f).triangle =
      ⟨pointAt (points data) a,pointAt (points data) b,pointAt (points data) c⟩ := by
  obtain ⟨p,hp⟩ := sorted_order (points data) a b c
  have ec (j : Fin 3) := BodyFacets.corner_label data m hm f hf j
  have e0 := ec 0
  have e1 := ec 1
  have e2 := ec 2
  rw [el] at e0 e1 e2
  have eqt : (faceAt m f).triangle = HullEdgeIncidence.labelTriangle (points data) (sort3 a b c) := by
    let t := (faceAt m f).triangle
    change t.a=_ at e0
    change t.b=_ at e1
    change t.c=_ at e2
    change (⟨t.a,t.b,t.c⟩ : SpatialTriangle)=_
    rw [e0,e1,e2]
    rfl
  exact ⟨p,by rw [eqt]; exact hp⟩

theorem ordered_face (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (a b c : Nat) (hf : sort3 a b c ∈ faceLabels data) :
    ∃f, f<m.faces.length ∧ ∃p : Order, spatial p (faceAt m f).triangle =
      ⟨pointAt (points data) a,pointAt (points data) b,pointAt (points data) c⟩ := by
  obtain ⟨f,hi,he⟩ := List.mem_iff_getElem.mp hf
  have hf : f<m.faces.length := by rw [BodyFacets.faces_length data m hm]; exact hi
  have el : (faceLabels data).getD f ⟨0,0,0⟩ = sort3 a b c := by rw [←List.getElem_eq_getD (h:=hi)]; exact he
  exact ⟨f,hf,ordered_face_at data m hm f a b c hf el⟩

theorem positive_development (s : SpatialTriangle) (d : Rat) (hd : AreaCertificate s d) :
    ∃q : Triangle Rat, Develops q s ∧ 0<TriangleSemantics.orient q.a q.b q.c := by
  let q := spatialRoot s d
  have hr := spatialRoot_realizes s d hd
  have env := spatialData_valid s d hd
  have hdv : Develops q s := DeterministicTreeChecker.realizes_develops _ _ _ hr
  obtain ⟨ua,uv,vv⟩ := hr
  simp only [embed_self] at ua uv vv
  have lag := lagrange (sub q.b q.a) (sub q.c q.a)
  change sq (sub q.b q.a)=_ at ua
  change dot (sub q.b q.a) (sub q.c q.a)=_ at uv
  change sq (sub q.c q.a)=_ at vv
  rw [ua,uv,vv] at lag
  have hx : TriangleSemantics.orient q.a q.b q.c≠0 := by
    intro z
    change det (sub q.b q.a) (sub q.c q.a)=0 at z
    rw [z] at lag
    have e := env.2
    have eq : d*d=0 := by change d*d=_ at e; grind
    rcases Rat.mul_eq_zero.mp eq with h|h <;> exact hd.1 h
  by_cases h : 0<TriangleSemantics.orient q.a q.b q.c
  · exact ⟨q,hdv,h⟩
  · exact ⟨_,SectionI.TheoremT.develops_mirror q s hdv,SectionI.TheoremT.mirror_orient_pos q (by grind)⟩

theorem actual_development (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (a b c : Nat) (hf : sort3 a b c ∈ faceLabels data) :
    ∃q : Triangle Rat, Develops q ⟨pointAt (points data) a,pointAt (points data) b,pointAt (points data) c⟩ ∧
      0<TriangleSemantics.orient q.a q.b q.c := by
  obtain ⟨f,hf,p,hp⟩ := ordered_face data m hm a b c hf
  have hv := (HullEdgeIncidence.meshFromData_decomposition data m hm).2.2.2
  have harea := area_permute p _ _ (hv.2.1 f hf).2
  rw [hp] at harea
  exact positive_development _ _ harea

end ConvexUnfolding.SectionJ.LinkFacets

#print axioms ConvexUnfolding.SectionJ.LinkFacets.actual_development
