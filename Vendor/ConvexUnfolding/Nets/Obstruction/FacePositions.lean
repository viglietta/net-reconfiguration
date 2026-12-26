module

public import ConvexUnfolding.Nets.Obstruction.CycleWalk
public import ConvexUnfolding.Nets.Obstruction.LinkCoverage
public import ConvexUnfolding.Nets.Obstruction.LinkSection
public import ConvexUnfolding.Nets.Obstruction.MeshFanCorners
public import ConvexUnfolding.Nets.Strong.BodyCorners

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Positions of retained neighbouring faces in the accepted spatial link
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.FacePositions

open ConvexUnfolding.BinaryTarget ConvexUnfolding.RationalArea ConvexUnfolding.MaskAdapter
open ConvexUnfolding.MaskPermutation ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI.Val (FaceOK LinkCycle StrictTri sort3 sort3_mem sort3_eq nxt nxt_lt)
open ConvexUnfolding.SectionI.Strong

def label (data : Data) (f : Nat) : FacetLabel := (faceLabels data).getD f ⟨0,0,0⟩

def Occurs (a : Nat) (F : FacetLabel) := a=F.a ∨ a=F.b ∨ a=F.c

def At (data : Data) (a : Nat) (cyc : List Nat) (f i : Nat) : Prop :=
  i<cyc.length ∧ label data f=sort3 a (cyc.getD i 0) (cyc.getD (nxt cyc.length i) 0)

private theorem organize (vs : List Q3) (F : FacetLabel) (a : Nat) (hf : FaceOK vs F) (ha : Occurs a F) :
    ∃b c, b<vs.length ∧ c<vs.length ∧ a≠b ∧ a≠c ∧ b≠c ∧ F=sort3 a b c ∧ StrictTri vs a b c := by
  obtain ⟨hab,hbc,hcn,hst⟩ := hf
  have aux (a b c : Nat) (e : sort3 a b c=F) : StrictTri vs a b c :=
    SectionI.Val.strictTri_of_sort3 (e.symm ▸ hst)
  rcases ha with rfl|rfl|rfl
  · have e : sort3 F.a F.b F.c=F := sort3_eq _ _ _ _ _ _ hab hbc (by grind) (by grind) (by grind)
    exact ⟨_,_,by omega,hcn,by omega,by omega,by omega,e.symm,aux _ _ _ e⟩
  · have e : sort3 F.b F.a F.c=F := sort3_eq _ _ _ _ _ _ hab hbc (by grind) (by grind) (by grind)
    exact ⟨_,_,by omega,hcn,by omega,by omega,by omega,e.symm,aux _ _ _ e⟩
  · have e : sort3 F.c F.a F.b=F := sort3_eq _ _ _ _ _ _ hab hbc (by grind) (by grind) (by grind)
    exact ⟨_,_,by omega,by omega,by omega,by omega,by omega,e.symm,aux _ _ _ e⟩

theorem exists_position (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (a : Nat) (cyc : List Nat) (hc : LinkCycle (faceLabels data) a cyc)
    (f : Nat) (hf : f<m.faces.length) (ha : Occurs a (label data f)) : ∃i, At data a cyc f i := by
  have ok := LinkSection.faceOK data m hm
  obtain ⟨b,c,hb,hc',hab,hac,hbc,el,hst⟩ := organize _ _ _ (ok _ (BodyFacets.facet_mem _ _ hm f hf)) ha
  obtain ⟨i,hi,h|h⟩ := LinkCoverage.facet_position ok hc hb hc' hab hac hbc hst
  · exact ⟨i,hi,by rw [h.1,h.2]; exact el⟩
  · exact ⟨i,hi,by rw [h.1,h.2,CycleWalk.sorted_swap]; exact el⟩

theorem position_injective (data : Data) (m : Mesh) (hm : meshFromData data=some m) (a : Nat) (cyc : List Nat)
    (f g i : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length)
    (h1 : At data a cyc f i) (h2 : At data a cyc g i) : f=g := by
  have h : label data f=label data g := h1.2.trans h2.2.symm
  have nn := SectionI.PropW.BodyView.facets_nodup data m hm
  have len := BodyFacets.faces_length data m hm
  exact (List.Nodup.getD_inj (show f<(faceLabels data).length by omega) (show g<(faceLabels data).length by omega) nn).mp h

theorem positions_adjacent (data : Data) (a : Nat) (cyc : List Nat) (hc : LinkCycle (faceLabels data) a cyc)
    (f g i j b : Nat) (h1 : At data a cyc f i) (h2 : At data a cyc g j) (hij : i≠j) (hba : b≠a)
    (hf : Occurs b (label data f)) (hg : Occurs b (label data g)) :
    j=nxt cyc.length i ∨ j=CycleWalk.pred cyc.length i := by
  have hi := h1.1
  have hj := h2.1
  have hk := hc.1
  have hd := hc.2.1
  have e (p q : Nat) (hp : p<cyc.length) (hq : q<cyc.length) (h : cyc.getD p 0=cyc.getD q 0) : p=q :=
    (List.Nodup.getD_inj hp hq hd).mp h
  unfold Occurs at hf hg
  rw [h1.2] at hf
  rw [h2.2] at hg
  have fi := (sort3_mem _ _ _ _).mp hf
  have gi := (sort3_mem _ _ _ _).mp hg
  rcases fi with z|z|z <;> rcases gi with w|w|w
  all_goals try contradiction
  · exact False.elim (hij (e i j hi hj (z.symm.trans w)))
  · have k := e i _ hi (nxt_lt _ _ (by omega)) (z.symm.trans w)
    rw [k,CycleWalk.inv_forward _ _ hj]; exact Or.inr rfl
  · exact Or.inl (e _ _ (nxt_lt _ _ (by omega)) hj (z.symm.trans w)).symm
  · have k := e _ _ (nxt_lt _ _ (by omega)) (nxt_lt _ _ (by omega)) (z.symm.trans w)
    have kk := congrArg (CycleWalk.pred cyc.length) k
    rw [CycleWalk.inv_forward _ _ hi,CycleWalk.inv_forward _ _ hj] at kk
    exact False.elim (hij kk)

theorem common_label (data : Data) (m : Mesh) (hm : meshFromData data=some m) (mask : List Bool)
    (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hinge : PairClasses.Hinge m mask f g)
    (a : Nat) (i j : Fin 3) (h1 : BodyFacets.labAt (label data f) i=a) (h2 : BodyFacets.labAt (label data g) j=a) :
    ∃ b, b≠a ∧ Occurs b (label data f) ∧ Occurs b (label data g) := by
  have hv := (HullEdgeIncidence.meshFromData_decomposition data m hm).2.2.2
  have distinct := BodyCorners.cornersDistinct_of_valid m hv
  have s1 := BodyFacets.corner_label data m hm f hf i
  have s2 := BodyFacets.corner_label data m hm g hg j
  change spatialCorner (faceAt m f).triangle i=pointAt (points data) (BodyFacets.labAt (label data f) i) at s1
  change spatialCorner (faceAt m g).triangle j=pointAt (points data) (BodyFacets.labAt (label data g) j) at s2
  rw [h1] at s1
  rw [h2] at s2
  obtain ⟨_,u,v,hui,_,join⟩ := MeshFanCorners.joint m mask hv (BodyFacets.noTwin_of_mesh _ _ hm) distinct _ _ hinge _ _ (s1.trans s2.symm)
  have pts := MeshFanCorners.joined_points m mask hv _ _ _ _ join
  have lb := BodyFacets.label_of_corner data m hm f g hf hg u v pts
  let b := BodyFacets.labAt (label data f) u
  refine ⟨b,?_,BodyFacets.labAt_cases _ _,?_⟩
  · intro eq
    apply distinct f hf i u hui
    rw [s1,BodyFacets.corner_label data m hm f hf u]
    exact congrArg (pointAt _) eq.symm
  · change Occurs (BodyFacets.labAt (label data f) u) (label data g)
    change BodyFacets.labAt (label data f) u=BodyFacets.labAt (label data g) v at lb
    rw [lb]; exact BodyFacets.labAt_cases _ _

end ConvexUnfolding.SectionJ.FacePositions

#print axioms ConvexUnfolding.SectionJ.FacePositions.common_label
