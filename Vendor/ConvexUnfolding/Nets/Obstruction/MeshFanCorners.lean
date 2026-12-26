module

public import ConvexUnfolding.Nets.Obstruction.FanGlue

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Ordering the actual corners of a two-hinge mask path

Two distinct retained hinges at the middle face give distinct nonapex
rays. The two-facets-per-edge result proves this even when the tree
visits its parent and children in different orders.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.MeshFanCorners

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI.Strong
open MeshGlue (MeshIdentified)

def pt (m : Mesh) (f : Nat) (i : Fin 3) := spatialCorner (faceAt m f).triangle i

def JoinedCorners (m : Mesh) (mask : List Bool) (f g : Nat) (i j : Fin 3) : Prop :=
  MeshIdentified m mask (f,i.val) (g,j.val)

theorem joined_points (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (f g : Nat) (i j : Fin 3) (h : JoinedCorners m mask f g i j) : pt m f i=pt m g j := by
  simpa only [pt,LemmaP.pointOf,MeshGlue.fin3_val] using LemmaP.meshIdentified_point m mask hm _ _ h

private theorem joint_forward (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (ht : GluedPart.NoTwinFaces m) (hd : LemmaP.CornersDistinct m) (ei : Nat)
    (he : ei<m.edges.length) (hb : mask.getD ei false=true) (i j : Fin 3)
    (ho : pt m (edgeAt m ei).face0 i=pt m (edgeAt m ei).face1 j) :
    JoinedCorners m mask (edgeAt m ei).face0 (edgeAt m ei).face1 i j ∧
    ∃ a b : Fin 3, i≠a ∧ j≠b ∧ JoinedCorners m mask (edgeAt m ei).face0 (edgeAt m ei).face1 a b := by
  let e := edgeAt m ei
  obtain ⟨hf,hg,hfg,hlr,hlr',hl,hr⟩ := hm.2.2 ei he
  have inj (a b : Fin 3) (he : pt m e.face1 a=pt m e.face1 b) : a=b := by
    apply Classical.byContradiction
    intro hne
    exact hd e.face1 hg a b hne he
  by_cases h : i=e.left0
  · have h' : j=e.left1 := inj _ _ (ho.symm.trans (h ▸ hl))
    rw [h,h']
    exact ⟨.left ei he hb,e.right0,e.right1,hlr,hlr',.right ei he hb⟩
  by_cases h' : i=e.right0
  · have h'' : j=e.right1 := inj _ _ (ho.symm.trans (h' ▸ hr))
    rw [h',h'']
    exact ⟨.right ei he hb,e.left0,e.left1,Ne.symm hlr,Ne.symm hlr',.left ei he hb⟩
  exfalso
  apply ht e.face0 e.face1 hf hg hfg
  intro k
  by_cases hk : k=e.left0
  · exact ⟨e.left1,hk ▸ hl⟩
  by_cases hk' : k=e.right0
  · exact ⟨e.right1,hk' ▸ hr⟩
  rw [GluedPart.fin3_cases k e.left0 e.right0 i hlr h h' hk hk']
  exact ⟨j,ho⟩

theorem joint (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (ht : GluedPart.NoTwinFaces m) (hd : LemmaP.CornersDistinct m) (f g : Nat)
    (hh : PairClasses.Hinge m mask f g) (i j : Fin 3) (ho : pt m f i=pt m g j) :
    JoinedCorners m mask f g i j ∧ ∃ a b : Fin 3, i≠a ∧ j≠b ∧ JoinedCorners m mask f g a b := by
  obtain ⟨e,he,hb,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hh
  · exact joint_forward m mask hm ht hd e he hb i j ho
  · obtain ⟨hp,b,a,hj,hi,hr⟩ := joint_forward m mask hm ht hd e he hb j i ho.symm
    exact ⟨.symm hp,a,b,hi,hj,.symm hr⟩

private theorem place_first_last (i k : Fin 3) (h : i≠k) :
    ∃ p : Order, p.first=i ∧ p.third=k := by
  rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases k with rfl|rfl|rfl <;>
    first | exact False.elim (h rfl) | exact ⟨.abc,rfl,rfl⟩ | exact ⟨.acb,rfl,rfl⟩ |
      exact ⟨.bac,rfl,rfl⟩ | exact ⟨.bca,rfl,rfl⟩ | exact ⟨.cab,rfl,rfl⟩ | exact ⟨.cba,rfl,rfl⟩

/-- Four identifications in an ordered three-face fan, read from the
actual mask and the spatial common corner of the three distinct faces. -/
theorem fan_orders (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (ht : GluedPart.NoTwinFaces m) (hd : LemmaP.CornersDistinct m) (htwo : LemmaP.EdgeTwoFaces m)
    (f g h : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hh : h<m.faces.length)
    (hfg : f≠g) (hfh : f≠h) (hgh : g≠h)
    (h1 : PairClasses.Hinge m mask f g) (h2 : PairClasses.Hinge m mask g h)
    (i j k : Fin 3) (e1 : pt m f i=pt m g j) (e2 : pt m g j=pt m h k) :
    ∃ p q r : Order, p.first=i ∧ q.first=j ∧ r.first=k ∧
      JoinedCorners m mask f g p.first q.first ∧ JoinedCorners m mask g h q.first r.first ∧
      JoinedCorners m mask f g p.third q.second ∧ JoinedCorners m mask g h q.third r.second := by
  obtain ⟨o1,fb,gb,hib,hjb,b1⟩ := joint m mask hm ht hd f g h1 i j e1
  obtain ⟨o2,gc,hc,hjc,hkc,b2⟩ := joint m mask hm ht hd g h h2 j k e2
  have ep := joined_points m mask hm f g fb gb b1
  have eq := joined_points m mask hm g h gc hc b2
  have hbc : gb≠gc := by
    intro he
    subst gc
    exact htwo f g h hf hg hh hfg hfh hgh (pt m g j) (pt m g gb) (hd g hg j gb hjb)
      ⟨i,e1⟩ ⟨fb,ep⟩ ⟨j,rfl⟩ ⟨gb,rfl⟩ ⟨k,e2.symm⟩ ⟨hc,eq.symm⟩
  obtain ⟨p,hpi,hpb⟩ := place_first_last i fb hib
  let q := fromPair j gb
  let r := fromPair k hc
  have q0 : q.first=j := fromPair_first _ _ hjb
  have q1 : q.second=gb := fromPair_second _ _ hjb
  have q2 : q.third=gc := by
    apply GluedPart.fin3_cases q.third j gb gc hjb (Ne.symm hjc) (Ne.symm hbc)
    · rw [←q0]; cases q <;> decide
    · rw [←q1]; cases q <;> decide
  have r0 : r.first=k := fromPair_first _ _ hkc
  have r1 : r.second=hc := fromPair_second _ _ hkc
  exact ⟨p,q,r,hpi,q0,r0,by rwa [hpi,q0],by rwa [q0,r0],by rwa [hpb,q1],by rwa [q2,r1]⟩

end ConvexUnfolding.SectionJ.MeshFanCorners

#print axioms ConvexUnfolding.SectionJ.MeshFanCorners.fan_orders
