module

public import ConvexUnfolding.Nets.Obstruction.ValidatedFanCone
public import ConvexUnfolding.Nets.Obstruction.ConicContact

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Three consecutive convex facets at a vertex of arbitrary degree

Extend the two outer facets until their outer rays agree in space. The three
support planes give a genuine trihedral cone enclosing the three original
faces. The original terminal sectors inherit its exact apex contact.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.ThreeFacetContact

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalArea ConvexUnfolding.SectionI.Strong

private def mix2 (o a b : Point Rat) (k l : Rat) : Point Rat :=
  (o.1+k*(a.1-o.1)+l*(b.1-o.1),o.2+k*(a.2-o.2)+l*(b.2-o.2))

private def mix3 (o a b : Q3) (k l : Rat) : Q3 :=
  ⟨o.x+k*(a.x-o.x)+l*(b.x-o.x),o.y+k*(a.y-o.y)+l*(b.y-o.y),o.z+k*(a.z-o.z)+l*(b.z-o.z)⟩

private theorem mix2_gram (o a b : Point Rat) (k l : Rat) :
    sq (sub (mix2 o a b k l) o) = k*k*sq (sub a o)+2*k*l*dot (sub a o) (sub b o)+l*l*sq (sub b o) ∧
    dot (sub (mix2 o a b k l) o) (sub b o)=k*dot (sub a o) (sub b o)+l*sq (sub b o) := by
  unfold mix2 sq dot sub
  grind

private theorem mix3_gram (o a b : Q3) (k l : Rat) :
    sq3 (sub3 (mix3 o a b k l) o) = k*k*sq3 (sub3 a o)+2*k*l*dot3 (sub3 a o) (sub3 b o)+l*l*sq3 (sub3 b o) ∧
    dot3 (sub3 (mix3 o a b k l) o) (sub3 b o)=k*dot3 (sub3 a o) (sub3 b o)+l*sq3 (sub3 b o) := by
  unfold mix3 sq3 dot3 sub3
  grind

private theorem mix_develops (o a b : Point Rat) (O A B : Q3) (k l : Rat)
    (h : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩) :
    Develops (⟨o,mix2 o a b k l,b⟩ : Triangle Rat) ⟨O,mix3 O A B k l,B⟩ := by
  have hG := develops_realizes _ _ 0 h
  simp only [Realizes,spatialData,sideU,sideV,embed_self] at hG
  obtain ⟨hu,hp,hv⟩ := hG
  have hs := mix2_gram o a b k l
  have ht := mix3_gram O A B k l
  have h1 : sq (sub (mix2 o a b k l) o)=sq3 (sub3 (mix3 O A B k l) O) := by
    rw [hs.1,ht.1,hu,hp,hv]
  have h2 : dot (sub (mix2 o a b k l) o) (sub b o)=dot3 (sub3 (mix3 O A B k l) O) (sub3 B O) := by
    rw [hs.2,ht.2,hp,hv]
  simp only [Develops,sideU,sideV,embed_self]
  refine ⟨h1,hv,?_⟩
  have h3 := triangle_third_sq (⟨o,mix2 o a b k l,b⟩ : Triangle Rat)
  dsimp only at h3
  rw [h3,sq3_sub,h1,h2,hv]

private theorem mix_orient (o a b : Point Rat) (k l : Rat) :
    orient o b (mix2 o a b k l)=k*orient o b a := by unfold mix2 orient; grind

/-- All three physical facets contribute their own metric. The three
support-sign conditions arise directly from their supporting planes.
No global layout acceptance or disjointness assumption is used. -/
theorem three_facet_contacts (o a b c d : Point Rat) (O A B C D : Q3)
    (h1 : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩)
    (h2 : Develops (⟨o,b,c⟩ : Triangle Rat) ⟨O,B,C⟩)
    (h3 : Develops (⟨o,c,d⟩ : Triangle Rat) ⟨O,C,D⟩)
    (hs1 : 0 < FanCone.signedVolume ⟨O,A,B⟩ C * FanCone.signedVolume ⟨O,A,B⟩ D)
    (hs2 : 0 < FanCone.signedVolume ⟨O,B,C⟩ A * FanCone.signedVolume ⟨O,B,C⟩ D)
    (hs3 : 0 < FanCone.signedVolume ⟨O,C,D⟩ A * FanCone.signedVolume ⟨O,C,D⟩ B)
    (hop : Opposite o b a c) (hop' : Opposite o c b d)
    (mark : Fin 3 → Bool) (hm : mark 0=true) :
    InteriorsDisjoint (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ ∧
      ClosedContact.ContactGlued (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ mark := by
  obtain ⟨α,β,γ,hα,hβ,hγ,hx,hy,hz⟩ :=
    FanCone.fan_coefficients (sub3 A O) (sub3 B O) (sub3 C O) (sub3 D O) hs1 hs2 hs3
  let k := α⁻¹
  have hk : 0<k := Rat.inv_pos.mpr hα
  have heq : α*k=1 := Rat.mul_inv_cancel _ (by grind)
  let u := mix2 o a b 1 (β*k)
  let v := mix2 o d c k (-γ*k)
  let E := mix3 O A B 1 (β*k)
  have ht1 : Develops (⟨o,u,b⟩ : Triangle Rat) ⟨O,E,B⟩ := mix_develops o a b O A B 1 _ h1
  have he : mix3 O D C k (-γ*k)=E := by
    unfold E mix3
    simp only [sub3] at hx hy hz
    congr 1 <;> grind
  have ht3r := mix_develops o d c O D C k (-γ*k) (MaskPermutation.develops_permute .acb _ _ h3)
  rw [he] at ht3r
  have ht3 : Develops (⟨o,c,v⟩ : Triangle Rat) ⟨O,C,E⟩ := MaskPermutation.develops_permute .acb _ _ ht3r
  have volume : dot3 (cross3 (sub3 E O) (sub3 B O)) (sub3 C O)=FanCone.signedVolume ⟨O,A,B⟩ C := by
    unfold E mix3 FanCone.signedVolume FanCone.triple dot3 cross3 sub3
    grind
  have hn : dot3 (cross3 (sub3 E O) (sub3 B O)) (sub3 C O)≠0 := by
    rw [volume]
    intro h
    rw [h] at hs1
    grind
  have ha : orient o b u=orient o b a := by
    unfold u
    rw [mix_orient]
    grind
  have hd : orient o c v=k*orient o c d := mix_orient _ _ _ _ _
  have hu : Opposite o b u c := by unfold Opposite at *; rwa [ha]
  have hv : Opposite o c b v := by
    unfold Opposite at hop' ⊢
    rw [hd]
    rcases hop' with ⟨h,h'⟩|⟨h,h'⟩
    · have h0 := Rat.mul_pos hk (show 0 < -orient o c d by grind)
      exact Or.inl ⟨h,by grind⟩
    · exact Or.inr ⟨h,Rat.mul_pos hk h'⟩
  have hbase := (TrihedralFan.trihedral_disjoint_and_contact o u b c v O E B C ht1 h2 ht3 hn hu hv
    (fun i => decide (i=0)) (by decide)).2
  apply ConicContact.restrict_sectors o a b c d u v hbase
  · have hpositive := Rat.mul_pos (show 0 < -β by grind) hk
    refine ⟨1,-β*k,by decide,Rat.le_of_lt hpositive,?_⟩
    unfold u mix2 FanOrder.vsub FanOrder.comb
    apply Prod.ext <;> dsimp only <;> grind
  · refine ⟨α,γ,Rat.le_of_lt hα,Rat.le_of_lt hγ,?_⟩
    unfold v mix2 FanOrder.vsub FanOrder.comb
    apply Prod.ext <;> dsimp only <;> grind
  · have e : orient o a b = -orient o b a := by unfold orient; grind
    rcases hop with _|_ <;> grind
  · exact hm


open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.BinaryTarget

/-- A literal validated mesh face, with its three spatial corners reordered. -/
def BodyFacet (m : Mesh) (t : SpatialTriangle) : Prop :=
  ∃ i, i<m.faces.length ∧ ∃ p : Order, spatial p (faceAt m i).triangle=t

private theorem facet_mem (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (t : SpatialTriangle) (hF : BodyFacet m t) :
    t.a∈points data ∧ t.b∈points data ∧ t.c∈points data := by
  obtain ⟨f,hf,p,rfl⟩ := hF
  obtain ⟨hh,hfaces,_,_⟩ := HullEdgeIncidence.meshFromData_decomposition data m hm
  have hf' : f<data.faces.length := by simpa only [hfaces,List.length_map] using hf
  let F := data.faces[f]
  have hl : F.label∈faceLabels data := List.mem_map.mpr ⟨F,List.getElem_mem hf',rfl⟩
  have hfacet : faceAt m f=spatialFace (points data) F := by
    show m.faces.getD f defaultFace=_
    rw [hfaces,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hf']
    rfl
  have hids := (mem_candidates _ _).mp ((hullFacets_membership _ _ hh F.label).mp hl).1
  have hmem (k : Fin 3) : spatialCorner (faceAt m f).triangle k∈points data := by
    rw [hfacet]
    rcases fin3_cases k with rfl|rfl|rfl
    · exact pointAt_mem _ F.label.a (by omega)
    · exact pointAt_mem _ F.label.b (by omega)
    · exact pointAt_mem _ F.label.c (by omega)
  exact ⟨hmem p.first,hmem p.second,hmem p.third⟩

private theorem sign_named (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (t : SpatialTriangle) (hf : BodyFacet m t) (v w : Q3) (hv : v∈points data) (hw : w∈points data)
    (hvn : v≠t.a ∧ v≠t.b ∧ v≠t.c) (hwn : w≠t.a ∧ w≠t.b ∧ w≠t.c) :
    0<FanCone.signedVolume t v*FanCone.signedVolume t w := by
  obtain ⟨f,hf,p,rfl⟩ := hf
  have outside (z : Q3) (hz : z≠(spatial p (faceAt m f).triangle).a ∧
      z≠(spatial p (faceAt m f).triangle).b ∧ z≠(spatial p (faceAt m f).triangle).c) :
      ∀k : Fin 3, z≠spatialCorner (faceAt m f).triangle k := by
    intro k
    cases p <;> rcases fin3_cases k with rfl|rfl|rfl <;>
      simp only [spatial,Order.first,Order.second,Order.third] at hz <;> grind
  exact FanCone.strict_common_side data m hm f hf p v w hv hw (outside v hvn) (outside w hwn)

/-- The terminal faces of any literal three-facet fan on the validated
body have disjoint interiors and closed contact only at their marked apex.
The opposite end rays may name the same target vertex. -/
theorem validated_three_facet_contacts (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (O A B C D : Q3) (hf1 : BodyFacet m ⟨O,A,B⟩) (hf2 : BodyFacet m ⟨O,B,C⟩)
    (hf3 : BodyFacet m ⟨O,C,D⟩) (hleft : [O,A,B,C].Nodup) (hright : [O,B,C,D].Nodup)
    (o a b c d : Point Rat)
    (h1 : Develops (⟨o,a,b⟩ : Triangle Rat) ⟨O,A,B⟩)
    (h2 : Develops (⟨o,b,c⟩ : Triangle Rat) ⟨O,B,C⟩)
    (h3 : Develops (⟨o,c,d⟩ : Triangle Rat) ⟨O,C,D⟩)
    (hop : Opposite o b a c) (hop' : Opposite o c b d)
    (mark : Fin 3 → Bool) (hmark : mark 0=true) :
    InteriorsDisjoint (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ ∧
      ClosedContact.ContactGlued (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ mark := by
  obtain ⟨_,hA,hB⟩ := facet_mem data m hm _ hf1
  obtain ⟨_,hC,hD⟩ := facet_mem data m hm _ hf3
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hleft hright
  by_cases he : A=D
  · subst D
    have hh := sign_named data m hm _ hf1 C C hC hC (by dsimp only; grind) (by dsimp only; grind)
    have hn : FanCone.signedVolume ⟨O,A,B⟩ C≠0 := by intro h; rw [h] at hh; grind
    exact TrihedralFan.trihedral_disjoint_and_contact o a b c d O A B C h1 h2 h3 hn hop hop' mark hmark
  · apply three_facet_contacts o a b c d O A B C D h1 h2 h3
    · exact sign_named data m hm _ hf1 C D hC hD (by dsimp only; grind) (by dsimp only; grind)
    · exact sign_named data m hm _ hf2 A D hA hD (by dsimp only; grind) (by dsimp only; grind)
    · exact sign_named data m hm _ hf3 A B hA hB (by dsimp only; grind) (by dsimp only; grind)
    · exact hop
    · exact hop'
    · exact hmark

end ConvexUnfolding.SectionJ.ThreeFacetContact

#print axioms ConvexUnfolding.SectionJ.ThreeFacetContact.three_facet_contacts

#print axioms ConvexUnfolding.SectionJ.ThreeFacetContact.validated_three_facet_contacts
