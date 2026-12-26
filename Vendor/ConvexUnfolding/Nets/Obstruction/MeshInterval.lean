module

public import ConvexUnfolding.Nets.Obstruction.DevelopedInterval
public import ConvexUnfolding.Nets.Obstruction.LinkInterval
public import ConvexUnfolding.Nets.Obstruction.VertexPairs
public import ConvexUnfolding.Nets.Strong.StrongRestrict

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strong closed contact and interior disjointness of a retained mesh face fan
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.MeshInterval

open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI.Strong
open ConvexUnfolding.SectionI.Val (LinkCycle nxt)
open FacePositions (label)

private theorem nd_order (t : Triangle Rat) (h : Nondegenerate t) (p : Order) : Nondegenerate (permute p t) := by
  cases p <;> simp [Nondegenerate,permute,Order.first,Order.second,Order.third,corner,orient] at h ⊢ <;> grind

theorem contacts (data : Data) (m : Mesh) (hm : meshFromData data=some m) (a : Nat) (cyc : List Nat)
    (hc : LinkCycle (faceLabels data) a cyc) (mask : List Bool) (F : Nat → Nat) (k : Nat) (hk : 3≤k)
    (hf : ∀i, i<k → F i<m.faces.length) (hs : ∀i j, i<j → j<k → F i≠F j)
    (anchor : ∀i, i<k → ∃u, BodyFacets.labAt (label data (F i)) u=a)
    (hinge : ∀i, i+1<k → PairClasses.Hinge m mask (F i) (F (i+1)))
    (q : Nat → Triangle Rat) (hgl : MaskGlued m mask q)
    (hdev : ∀f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hdis : ∀i, i+1<k → InteriorsDisjoint (q (F i)) (q (F (i+1)))) :
    InteriorsDisjoint (q (F 0)) (q (F (k-1))) ∧ ClosedContact.ContactGlued (q (F 0)) (q (F (k-1)))
      (fun z => MeshGlue.meshGlueB m mask (F 0) (F (k-1)) z.val) := by
  classical
  obtain ⟨l,hl,kl,pos⟩ := LinkInterval.ordered data m hm a cyc hc mask F k (by omega) hf hs anchor hinge
  have ord (i : Nat) (hi : i<k) : ∃p : Order, spatial p (faceAt m (F i)).triangle=ActualLinkDefect.tri data a l i := by
    have e := (pos i hi).2
    have il : i<l.length := by omega
    have u := LinkFacets.ordered_face_at data m hm (F i) a (l.getD i 0) (l.getD (nxt l.length i) 0) (hf i hi) e
    simpa only [ActualLinkDefect.tri,LinkSection.index,Nat.mod_eq_of_lt il,LinkSection.succ_eq l i il] using u
  let p := fun i => if h : i<k then Classical.choose (ord i h) else .abc
  have oe (i : Nat) (hi : i<k) : spatial (p i) (faceAt m (F i)).triangle=ActualLinkDefect.tri data a l i := by
    simpa only [p,dite_eq_left hi] using Classical.choose_spec (ord i hi)
  let s := fun i => permute (p i) (q (F i))
  have hv := (HullEdgeIncidence.meshFromData_decomposition data m hm).2.2.2
  have twin := BodyFacets.noTwin_of_mesh data m hm
  have dist := BodyCorners.cornersDistinct_of_valid m hv
  have joins (i : Nat) (hi : i+1<k) :
      MeshFanCorners.JoinedCorners m mask (F i) (F (i+1)) (p i).first (p (i+1)).first ∧
      MeshFanCorners.JoinedCorners m mask (F i) (F (i+1)) (p i).third (p (i+1)).second := by
    have e := oe i (by omega)
    have f := oe (i+1) hi
    have aa := (congrArg SpatialTriangle.a e).trans (congrArg SpatialTriangle.a f).symm
    have bb := (congrArg SpatialTriangle.c e).trans (congrArg SpatialTriangle.b f).symm
    exact ⟨(MeshFanCorners.joint m mask hv twin dist _ _ (hinge i hi) _ _ aa).1,
      (MeshFanCorners.joint m mask hv twin dist _ _ (hinge i hi) _ _ bb).1⟩
  have planar (f g : Nat) (i j : Fin 3) (he : MeshFanCorners.JoinedCorners m mask f g i j) :
      corner (q f) i=corner (q g) j := by
    simpa only [MeshGlue.fin3_val] using VertexRays.identified_developed m mask q hgl he
  have glue (i : Nat) (hi : i+1<k) : (s i).a=(s (i+1)).a ∧ (s i).c=(s (i+1)).b :=
    ⟨planar _ _ _ _ (joins i hi).1,planar _ _ _ _ (joins i hi).2⟩
  have sd (i : Nat) (hi : i<k) : Develops (s i) (ActualLinkDefect.tri data a l i) := by
    rw [←oe i hi]; exact develops_permute _ _ _ (hdev _ (hf i hi))
  have nd (i : Nat) (hi : i<k) : Nondegenerate (s i) :=
    nd_order _ (HingeContact.develop_nondegenerate m hv _ _ (hf i hi) (hdev _ (hf i hi))) _
  have di (i : Nat) (hi : i+1<k) : InteriorsDisjoint (s i) (s (i+1)) :=
    (disjoint_permute _ _ _ _).mpr (hdis i hi)
  obtain ⟨contact,weak⟩ := DevelopedInterval.contact data m hm a l hl s k hk kl sd nd glue di
  have connected (i : Nat) (hi : i<k) : MeshFanCorners.JoinedCorners m mask (F 0) (F i) (p 0).first (p i).first := by
    induction i with
    | zero => exact .refl _
    | succ i ih => exact .trans (ih (by omega)) (joins i hi).1
  let mark := fun z : Fin 3 => MeshGlue.meshGlueB m mask (F 0) (F (k-1)) z.val
  have marked : mark ((p 0).index 0)=true :=
    (GluedPart.meshGlueB_iff m mask hv _ _ _ (hf 0 (by omega)) (hf (k-1) (by omega)) (p 0).first.isLt).mpr
      ⟨(p (k-1)).first.val,(p (k-1)).first.isLt,connected (k-1) (by omega)⟩
  exact ⟨(disjoint_permute _ _ _ _).mp weak,
    (Restrict.contact_permute _ _ _ _ _).mp (contact (fun z => mark ((p 0).index z)) marked)⟩

end ConvexUnfolding.SectionJ.MeshInterval

#print axioms ConvexUnfolding.SectionJ.MeshInterval.contacts
