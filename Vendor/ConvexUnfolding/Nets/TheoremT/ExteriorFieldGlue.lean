module

public import ConvexUnfolding.Nets.TheoremT.OrientationFacts
public import ConvexUnfolding.Nets.Unfoldings.SourceHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual field agreement along every selected exterior hinge
Only actual retained checker edges and their literal corner labels are used.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.CT
open ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

noncomputable section

/-- The exact checker-to-original exterior corner binding. -/
def ExteriorOrderLabels (x mask : W) (ord : Nat → Order) : Prop :=
  ∀ f, f<1797 → ∀ k : Fin 3,
    Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ord f).index k)=
      Labels.labelAt ((extFaces (srcN x)).getD f (0,0,0)) k

theorem labelAt_HGTcorner (t : Tri) (k : Fin 3) : Labels.labelAt t k=HGT.corner t k.val := rfl

theorem exterior_labT (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (f : Nat) (hf : f<1797) (k : Fin 3) :
    RT.labT (Labels.labelOfData (Labels.data x)) (Labels.mesh x) mask
      (exteriorTreeFace x mask f) ((ord f).index k)=
      Labels.labelAt ((extFaces (srcN x)).getD f (0,0,0)) k := by
  rw [Labels.labT_eq_recordLabel x src hx mask hr _ (exterior_tree_lt x src hx mask hr f hf)]
  exact hord f hf k

theorem exterior_edge_corners (N z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false) :
    ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
      Labels.labelAt ((extFaces N).getD (I0 z).1 (0,0,0)) a=(shiftPair N (E0 z)).1 ∧
      Labels.labelAt ((extFaces N).getD (I0 z).1 (0,0,0)) b=(shiftPair N (E0 z)).2 ∧
      Labels.labelAt ((extFaces N).getD (I0 z).2 (0,0,0)) c=(shiftPair N (E0 z)).1 ∧
      Labels.labelAt ((extFaces N).getD (I0 z).2 (0,0,0)) d=(shiftPair N (E0 z)).2 := by
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have hf : (I0 z).1<1797 := by omega
  obtain ⟨a,b,ha,hb,hab,ha',hb'⟩ := Ext.hasEdge_corner _ _
    ((X1H.orig_hasEdge N z hz hnp _ hf).mpr (Or.inl rfl))
  obtain ⟨c,d,hc,hd,hcd,hc',hd'⟩ := Ext.hasEdge_corner _ _
    ((X1H.orig_hasEdge N z hz hnp _ hg).mpr (Or.inr rfl))
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,
    fun h => hab (congrArg Fin.val h),fun h => hcd (congrArg Fin.val h),ha',hb',hc',hd'⟩

theorem exterior_order_field_edge (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldGlued (trF (Labels.mesh x) mask)
      (DeterministicTreeChecker.parent (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.left (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.right (trIn (Labels.mesh x) mask)) U)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false)
    (hb : mask.getD (extPos (srcN x) z) false=true)
    (a b c d : Fin 3)
    (ha : Labels.labelAt ((extFaces (srcN x)).getD (I0 z).1 (0,0,0)) a=(shiftPair (srcN x) (E0 z)).1)
    (hb' : Labels.labelAt ((extFaces (srcN x)).getD (I0 z).1 (0,0,0)) b=(shiftPair (srcN x) (E0 z)).2)
    (hc : Labels.labelAt ((extFaces (srcN x)).getD (I0 z).2 (0,0,0)) c=(shiftPair (srcN x) (E0 z)).1)
    (hd : Labels.labelAt ((extFaces (srcN x)).getD (I0 z).2 (0,0,0)) d=(shiftPair (srcN x) (E0 z)).2) :
    U (exteriorTreeFace x mask (I0 z).1) ((ord (I0 z).1).index a)=
      U (exteriorTreeFace x mask (I0 z).2) ((ord (I0 z).2).index c) ∧
    U (exteriorTreeFace x mask (I0 z).1) ((ord (I0 z).1).index b)=
      U (exteriorTreeFace x mask (I0 z).2) ((ord (I0 z).2).index d) := by
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have hf : (I0 z).1<1797 := by omega
  obtain ⟨he,heq,hfaces⟩ := exterior_record_edge x src hx mask z hz hnp
  have hla := (exterior_labT x src hx mask hr ord hord _ hf a).trans ha
  have hlb := (exterior_labT x src hx mask hr ord hord _ hf b).trans hb'
  have hlc := (exterior_labT x src hx mask hr ord hord _ hg c).trans hc
  have hld := (exterior_labT x src hx mask hr ord hord _ hg d).trans hd
  rw [← heq] at hla hlb hlc hld
  exact retained_route_label_glue (Labels.mesh x) mask (Labels.mesh_valid x src hx) hr
    (Labels.labelOfData (Labels.data x)) U hU (actual_record_labels_injective x src hx mask hr)
    _ he hb _ _ hfaces _ _ _ _ hla hlb hlc hld

/-- Shared original labels suffice; no independent field gluing premise is
added at the exterior/model level. -/
theorem exterior_order_field_shared (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldGlued (trF (Labels.mesh x) mask)
      (DeterministicTreeChecker.parent (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.left (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.right (trIn (Labels.mesh x) mask)) U)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false)
    (hb : mask.getD (extPos (srcN x) z) false=true) (a c : Fin 3)
    (ha : Labels.labelAt ((extFaces (srcN x)).getD (I0 z).1 (0,0,0)) a=
      Labels.labelAt ((extFaces (srcN x)).getD (I0 z).2 (0,0,0)) c) :
    U (exteriorTreeFace x mask (I0 z).1) ((ord (I0 z).1).index a)=
      U (exteriorTreeFace x mask (I0 z).2) ((ord (I0 z).2).index c) := by
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have hf : (I0 z).1<1797 := by omega
  obtain ⟨a',b',c',d',_,_,ha',hb',hc',hd'⟩ := exterior_edge_corners (srcN x) z hz hnp
  have hgU := exterior_order_field_edge x src hx mask hr U hU ord hord z hz hnp hb a' b' c' d' ha' hb' hc' hd'
  rcases exterior_common_corner (srcN x) z hz hnp a c ha with hl|hl
  · have ea := exterior_label_injective (srcN x) _ hf a a' (hl.trans ha'.symm)
    have ec := exterior_label_injective (srcN x) _ hg c c' (ha.symm.trans (hl.trans hc'.symm))
    subst a; subst c
    exact hgU.1
  · have ea := exterior_label_injective (srcN x) _ hf a b' (hl.trans hb'.symm)
    have ec := exterior_label_injective (srcN x) _ hg c d' (ha.symm.trans (hl.trans hd'.symm))
    subst a; subst c
    exact hgU.2

/-- The transported actual field supplies ModelSelector's full hinge premise. -/
theorem actual_selected_corner_glued (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (U : Nat → Fin 3 → Point Rat)
    (hU : FieldGlued (trF (Labels.mesh x) mask)
      (DeterministicTreeChecker.parent (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.left (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.right (trIn (Labels.mesh x) mask)) U)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (s t : Triangle Rat) :
    SelectedCornerGlued (refP o) (srcN x) e (exteriorFrameField s t x mask ord U) := by
  intro h hm a c ha _
  obtain ⟨z,hz,hb,hnp,rfl⟩ := mem_selectedHinges _ _ _ h hm
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have hf : (I0 z).1<1797 := by omega
  simp only [← labelAt_HGTcorner] at ha
  have hlabels := congrArg (lorig (srcN x) (layoutOf (refP o) (srcN x) e)) ha
  rw [table_corner_origin _ _ _ _ hf a,table_corner_origin _ _ _ _ hg c] at hlabels
  exact congrArg (pullVector s t) (exterior_order_field_shared x src hx mask hr U hU ord hord
    z hz hnp (actual_exterior_bit _ mask e he z hz hb) a c hlabels).symm

#print axioms exterior_order_field_shared
#print axioms actual_selected_corner_glued
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
