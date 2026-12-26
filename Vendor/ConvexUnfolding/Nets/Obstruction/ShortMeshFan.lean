module

public import ConvexUnfolding.Nets.Obstruction.MeshFanCorners
public import ConvexUnfolding.Nets.Obstruction.ThreeFacetContact
public import ConvexUnfolding.Nets.Strong.BodyFacets

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A two-hinge fan in original mesh numbering

The plane layout is supplied only with the two consecutive hinge
disjointness facts. All spatial metrics, corner orders and the terminal
pair's marked apex come from the validated body and the given mask.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.ShortMeshFan

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI.Strong
open MeshFanCorners (pt JoinedCorners)

private theorem ordered_nondegenerate (t : Triangle Rat) (h : Nondegenerate t) (p : Order) :
    Nondegenerate (permute p t) := by
  cases p <;> simp [Nondegenerate,permute,Order.first,Order.second,Order.third,corner,orient] at h ⊢ <;> grind

private theorem not_twins (m : Mesh) (ht : GluedPart.NoTwinFaces m) (f g : Nat)
    (hf : f<m.faces.length) (hg : g<m.faces.length) (hfg : f≠g) (p q : Order) :
    ¬∀i : Fin 3, ∃j : Fin 3, spatialCorner (spatial p (faceAt m f).triangle) i =
        spatialCorner (spatial q (faceAt m g).triangle) j := by
  intro h
  apply ht f g hf hg hfg
  intro i
  obtain ⟨j,he⟩ := h (p.inverse.index i)
  exact ⟨q.index j,by simpa only [spatialCorner_spatial,inverse_index] using he⟩

private theorem original (data : Data) (m : Mesh) (hm0 : meshFromData data=some m)
    (mask : List Bool) (hm : MeshValid m) (ht : GluedPart.NoTwinFaces m)
    (hd : LemmaP.CornersDistinct m) (htwo : LemmaP.EdgeTwoFaces m)
    (q : Nat → Triangle Rat) (hgl : MaskGlued m mask q)
    (hdev : ∀f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (f g h : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hh : h<m.faces.length)
    (hfg : f≠g) (hfh : f≠h) (hgh : g≠h)
    (h1 : PairClasses.Hinge m mask f g) (h2 : PairClasses.Hinge m mask g h)
    (i j k : Fin 3) (e1 : pt m f i=pt m g j) (e2 : pt m g j=pt m h k)
    (hdis1 : InteriorsDisjoint (q f) (q g)) (hdis2 : InteriorsDisjoint (q g) (q h)) :
    InteriorsDisjoint (q f) (q h) ∧
      ClosedContact.ContactGlued (q f) (q h) (fun z => MeshGlue.meshGlueB m mask f h z.val) := by
  obtain ⟨pf,pg,ph,_,_,_,jo,jo',jb,jc⟩ :=
    MeshFanCorners.fan_orders m mask hm ht hd htwo f g h hf hg hh hfg hfh hgh h1 h2 i j k e1 e2
  let F := spatial pf (faceAt m f).triangle
  let G := spatial pg (faceAt m g).triangle
  let H := spatial ph (faceAt m h).triangle
  let s := permute pf (q f)
  let t := permute pg (q g)
  let u := permute ph (q h)
  have sa : F.a=G.a := MeshFanCorners.joined_points m mask hm _ _ _ _ jo
  have sb : F.c=G.b := MeshFanCorners.joined_points m mask hm _ _ _ _ jb
  have sc : H.a=G.a := (MeshFanCorners.joined_points m mask hm _ _ _ _ jo').symm
  have sd : H.b=G.c := (MeshFanCorners.joined_points m mask hm _ _ _ _ jc).symm
  have planar (f g : Nat) (i j : Fin 3) (he : JoinedCorners m mask f g i j) :
      corner (q f) i=corner (q g) j := by
    simpa only [MeshGlue.fin3_val] using VertexRays.identified_developed m mask q hgl he
  have pa : s.a=t.a := planar _ _ _ _ jo
  have pb : s.c=t.b := planar _ _ _ _ jb
  have pc : u.a=t.a := (planar _ _ _ _ jo').symm
  have pd : u.b=t.c := (planar _ _ _ _ jc).symm
  have Fshape : F=⟨G.a,F.b,G.b⟩ := calc
    F=⟨F.a,F.b,F.c⟩ := rfl
    _=_ := by rw [sa,sb]
  have Hshape : H=⟨G.a,G.c,H.c⟩ := calc
    H=⟨H.a,H.b,H.c⟩ := rfl
    _=_ := by rw [sc,sd]
  have Sshape : s=⟨t.a,s.b,t.b⟩ := calc
    s=⟨s.a,s.b,s.c⟩ := rfl
    _=_ := by rw [pa,pb]
  have Ushape : u=⟨t.a,t.c,u.c⟩ := calc
    u=⟨u.a,u.b,u.c⟩ := rfl
    _=_ := by rw [pc,pd]
  have inequ (l : Nat) (hl : l<m.faces.length) (r : Order) :
      let T := spatial r (faceAt m l).triangle
      T.a≠T.b ∧ T.a≠T.c ∧ T.b≠T.c :=
    ⟨hd l hl _ _ (by cases r <;> decide),hd l hl _ _ (by cases r <;> decide),
      hd l hl _ _ (by cases r <;> decide)⟩
  have Fne : F.a≠F.b ∧ F.a≠F.c ∧ F.b≠F.c := inequ f hf pf
  have Gne : G.a≠G.b ∧ G.a≠G.c ∧ G.b≠G.c := inequ g hg pg
  have Hne : H.a≠H.b ∧ H.a≠H.c ∧ H.b≠H.c := inequ h hh ph
  have hac : F.b≠G.c := by
    intro hc
    apply not_twins m ht f g hf hg hfg pf pg
    intro l
    rcases fin3_cases l with rfl|rfl|rfl
    · exact ⟨0,sa⟩
    · exact ⟨2,hc⟩
    · exact ⟨1,sb⟩
  have hbd : G.b≠H.c := by
    intro hb
    apply not_twins m ht g h hg hh hgh pg ph
    intro l
    rcases fin3_cases l with rfl|rfl|rfl
    · exact ⟨0,sc.symm⟩
    · exact ⟨2,hb⟩
    · exact ⟨1,sd.symm⟩
  have hL : [G.a,F.b,G.b,G.c].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    grind
  have hR : [G.a,G.b,G.c,H.c].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true]
    grind
  have realS : Develops s F := develops_permute pf _ _ (hdev f hf)
  have realT : Develops t G := develops_permute pg _ _ (hdev g hg)
  have realU : Develops u H := develops_permute ph _ _ (hdev h hh)
  have nf : Nondegenerate s := ordered_nondegenerate _ (HingeContact.develop_nondegenerate m hm _ f hf (hdev f hf)) pf
  have ng : Nondegenerate t := ordered_nondegenerate _ (HingeContact.develop_nondegenerate m hm _ g hg (hdev g hg)) pg
  have nh : Nondegenerate u := ordered_nondegenerate _ (HingeContact.develop_nondegenerate m hm _ h hh (hdev h hh)) ph
  have op12 : Opposite t.a t.b s.b t.c := by
    have dd : InteriorsDisjoint s t := (disjoint_permute pf pg _ _).mpr hdis1
    have vv := (disjoint_permute .acb .abc s t).mpr dd
    have vvS := ordered_nondegenerate s nf .acb
    rw [Sshape] at vv vvS
    exact disjoint_shared_edge_opposite _ _ _ _ vvS ng vv
  have op23 : Opposite t.a t.c t.b u.c := by
    have dd : InteriorsDisjoint t u := (disjoint_permute pg ph _ _).mpr hdis2
    have vv := (disjoint_permute .acb .abc t u).mpr dd
    have vvT := ordered_nondegenerate t ng .acb
    rw [Ushape] at vv nh
    exact disjoint_shared_edge_opposite _ _ _ _ vvT nh vv
  have marked : MeshGlue.meshGlueB m mask f h pf.first.val=true :=
    (GluedPart.meshGlueB_iff m mask hm f h pf.first.val hf hh pf.first.isLt).mpr
      ⟨ph.first.val,ph.first.isLt,.trans jo jo'⟩
  have B1 : ThreeFacetContact.BodyFacet m F := ⟨f,hf,pf,rfl⟩
  have B2 : ThreeFacetContact.BodyFacet m G := ⟨g,hg,pg,rfl⟩
  have B3 : ThreeFacetContact.BodyFacet m H := ⟨h,hh,ph,rfl⟩
  rw [Fshape] at B1 realS
  rw [Hshape] at B3 realU
  rw [Sshape] at realS
  rw [Ushape] at realU
  have hp := ThreeFacetContact.validated_three_facet_contacts data m hm0 G.a F.b G.b G.c H.c
    B1 B2 B3 hL hR t.a s.b t.b t.c u.c realS realT realU op12 op23
    (fun l => MeshGlue.meshGlueB m mask f h (pf.index l).val) marked
  have both : InteriorsDisjoint s u ∧ ClosedContact.ContactGlued s u
      (fun l => MeshGlue.meshGlueB m mask f h (pf.index l).val) := by
    rw [Sshape,Ushape]
    exact hp
  exact ⟨(disjoint_permute pf ph _ _).mp both.1,(Restrict.contact_permute pf ph _ _ _).mp both.2⟩

/-- Original mesh numbering, any input accepted by the full target validator. -/
theorem two_hinge_mesh_contact (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (mask : List Bool) (q : Nat → Triangle Rat) (hgl : MaskGlued m mask q)
    (hdev : ∀f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (f g h : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hh : h<m.faces.length)
    (hfg : f≠g) (hfh : f≠h) (hgh : g≠h)
    (h1 : PairClasses.Hinge m mask f g) (h2 : PairClasses.Hinge m mask g h)
    (i j k : Fin 3) (e1 : pt m f i=pt m g j) (e2 : pt m g j=pt m h k)
    (hdis1 : InteriorsDisjoint (q f) (q g)) (hdis2 : InteriorsDisjoint (q g) (q h)) :
    InteriorsDisjoint (q f) (q h) ∧
      ClosedContact.ContactGlued (q f) (q h) (fun z => MeshGlue.meshGlueB m mask f h z.val) := by
  have hv := (HullEdgeIncidence.meshFromData_decomposition data m hm).2.2.2
  exact original data m hm mask hv (BodyFacets.noTwin_of_mesh data m hm)
    (BodyCorners.cornersDistinct_of_valid m hv) (BodyFacets.edgeTwo_of_mesh data m hm)
    q hgl hdev f g h hf hg hh hfg hfh hgh h1 h2 i j k e1 e2 hdis1 hdis2

end ConvexUnfolding.SectionJ.ShortMeshFan

#print axioms ConvexUnfolding.SectionJ.ShortMeshFan.two_hinge_mesh_contact
