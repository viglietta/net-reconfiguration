module

public import ConvexUnfolding.Nets.TheoremT.ExteriorFieldGlue
public import ConvexUnfolding.Nets.TheoremT.OrientationAlgebra

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Corresponding actual and nominal exterior hinge geometry
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.CT
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

noncomputable section

theorem remaining_reverse (a b : Fin 3) : remaining b a=remaining a b := by
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl <;> rfl

theorem opposite_endpoints_reverse (a b p q : Point Rat) (h : Opposite b a p q) :
    Opposite a b p q := by
  have hp : orient b a p= -orient a b p := by unfold orient; grind
  have hq : orient b a q= -orient a b q := by unfold orient; grind
  unfold Opposite at h ⊢
  rw [hp,hq] at h
  grind only

theorem exterior_order_opposite_edge (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (q : Nat → Triangle Rat)
    (hq : ConvexUnfolding.SectionJ.Fib.RefTreeGeometry
      (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false)
    (hb : mask.getD (extPos (srcN x) z) false=true)
    (a b c d : Fin 3) (hab : a≠b) (hcd : c≠d)
    (ha : Labels.labelAt ((extFaces (srcN x)).getD (I0 z).1 (0,0,0)) a=(shiftPair (srcN x) (E0 z)).1)
    (hb' : Labels.labelAt ((extFaces (srcN x)).getD (I0 z).1 (0,0,0)) b=(shiftPair (srcN x) (E0 z)).2)
    (hc : Labels.labelAt ((extFaces (srcN x)).getD (I0 z).2 (0,0,0)) c=(shiftPair (srcN x) (E0 z)).1)
    (hd : Labels.labelAt ((extFaces (srcN x)).getD (I0 z).2 (0,0,0)) d=(shiftPair (srcN x) (E0 z)).2) :
    let Q := fun f => permute (ord f) (q (exteriorTreeFace x mask f))
    Opposite (corner (Q (I0 z).1) a) (corner (Q (I0 z).1) b)
      (corner (Q (I0 z).1) (remaining a b)) (corner (Q (I0 z).2) (remaining c d)) := by
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have hf : (I0 z).1<1797 := by omega
  obtain ⟨he,heq,hfaces⟩ := exterior_record_edge x src hx mask z hz hnp
  have hla := (exterior_labT x src hx mask hr ord hord _ hf a).trans ha
  have hlb := (exterior_labT x src hx mask hr ord hord _ hf b).trans hb'
  have hlc := (exterior_labT x src hx mask hr ord hord _ hg c).trans hc
  have hld := (exterior_labT x src hx mask hr ord hord _ hg d).trans hd
  rw [← heq] at hla hlb hlc hld
  have hop := retained_route_label_opposite (Labels.mesh x) mask (Labels.mesh_valid x src hx) hr
    (Labels.labelOfData (Labels.data x)) q hq.1 hq.2.2
    (actual_record_labels_injective x src hx mask hr) _ he hb _ _ hfaces _ _ _ _ hla hlb hlc hld
  simpa only [corner_permute,index_remaining _ _ _ hab,index_remaining _ _ _ hcd] using hop

theorem exterior_order_opposite_shared (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (q : Nat → Triangle Rat)
    (hq : ConvexUnfolding.SectionJ.Fib.RefTreeGeometry
      (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false)
    (hb : mask.getD (extPos (srcN x) z) false=true)
    (a b c d : Fin 3) (hab : a≠b) (hcd : c≠d)
    (ha : Labels.labelAt ((extFaces (srcN x)).getD (I0 z).1 (0,0,0)) a=
      Labels.labelAt ((extFaces (srcN x)).getD (I0 z).2 (0,0,0)) c)
    (hb' : Labels.labelAt ((extFaces (srcN x)).getD (I0 z).1 (0,0,0)) b=
      Labels.labelAt ((extFaces (srcN x)).getD (I0 z).2 (0,0,0)) d) :
    let Q := fun f => permute (ord f) (q (exteriorTreeFace x mask f))
    Opposite (corner (Q (I0 z).1) a) (corner (Q (I0 z).1) b)
      (corner (Q (I0 z).1) (remaining a b)) (corner (Q (I0 z).2) (remaining c d)) := by
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have hf : (I0 z).1<1797 := by omega
  rcases exterior_common_corner (srcN x) z hz hnp a c ha with ha''|ha'' <;>
    rcases exterior_common_corner (srcN x) z hz hnp b d hb' with hb''|hb''
  · exact False.elim (hab (exterior_label_injective (srcN x) _ hf a b (ha''.trans hb''.symm)))
  · exact exterior_order_opposite_edge x src hx mask hr o q hq ord hord z hz hnp hb a b c d hab hcd
      ha'' hb'' (ha.symm.trans ha'') (hb'.symm.trans hb'')
  · have h := exterior_order_opposite_edge x src hx mask hr o q hq ord hord z hz hnp hb
      b a d c (Ne.symm hab) (Ne.symm hcd) hb'' ha'' (hb'.symm.trans hb'') (ha.symm.trans ha'')
    rw [remaining_reverse a b,remaining_reverse c d] at h
    exact opposite_endpoints_reverse _ _ _ _ h
  · exact False.elim (hab (exterior_label_injective (srcN x) _ hf a b (ha''.trans hb''.symm)))

/-- Corresponding opposite hinges for the actual and literal model triangles. -/
theorem actual_nominal_hinge (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : ConvexUnfolding.SectionJ.Fib.RefTreeGeometry
      (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (hd : decode (srcN x) e=true)
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈selectedHinges (srcN x) e (layoutOf (refP o) (srcN x) e)) :
    let Q := fun f => permute (ord f) (q (exteriorTreeFace x mask f))
    let P := nominalLayout (refP o) (srcN x) e
    ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
      corner (Q h.1) a=corner (Q h.2.1) c ∧ corner (Q h.1) b=corner (Q h.2.1) d ∧
      corner (P h.1) a=corner (P h.2.1) c ∧ corner (P h.1) b=corner (P h.2.1) d ∧
      Opposite (corner (Q h.1) a) (corner (Q h.1) b)
        (corner (Q h.1) (remaining a b)) (corner (Q h.2.1) (remaining c d)) ∧
      Opposite (corner (P h.1) a) (corner (P h.1) b)
        (corner (P h.1) (remaining a b)) (corner (P h.2.1) (remaining c d)) := by
  obtain ⟨z,hz,hbit,hnp,rfl⟩ := mem_selectedHinges _ _ _ h hm
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have hf : (I0 z).1<1797 := by omega
  obtain ⟨⟨a,b,ha,hb,hab,ha',hb'⟩,⟨c,d,hc,hd',hcd,hc',hd''⟩⟩ :=
    hinge_corners (refP o) (srcN x) e hd _ hm
  let a' : Fin 3 := ⟨a,ha⟩
  let b' : Fin 3 := ⟨b,hb⟩
  let c' : Fin 3 := ⟨c,hc⟩
  let d' : Fin 3 := ⟨d,hd'⟩
  have hab' : a'≠b' := fun h => hab (congrArg Fin.val h)
  have hcd' : c'≠d' := fun h => hcd (congrArg Fin.val h)
  have hla : Labels.labelAt (lface (layoutOf (refP o) (srcN x) e) (I0 z).1) a'=
      Labels.labelAt (lface (layoutOf (refP o) (srcN x) e) (I0 z).2) c' := by
    rw [labelAt_HGTcorner,labelAt_HGTcorner]
    exact ha'.trans hc'.symm
  have hlb : Labels.labelAt (lface (layoutOf (refP o) (srcN x) e) (I0 z).1) b'=
      Labels.labelAt (lface (layoutOf (refP o) (srcN x) e) (I0 z).2) d' := by
    rw [labelAt_HGTcorner,labelAt_HGTcorner]
    exact hb'.trans hd''.symm
  have hoa := congrArg (lorig (srcN x) (layoutOf (refP o) (srcN x) e)) hla
  have hob := congrArg (lorig (srcN x) (layoutOf (refP o) (srcN x) e)) hlb
  rw [table_corner_origin _ _ _ _ hf a',table_corner_origin _ _ _ _ hg c'] at hoa
  rw [table_corner_origin _ _ _ _ hf b',table_corner_origin _ _ _ _ hg d'] at hob
  have hG : FieldGlued (trF (Labels.mesh x) mask)
      (DeterministicTreeChecker.parent (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.left (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.right (trIn (Labels.mesh x) mask))
      (fun i k => corner (q i) k) := by
    intro t ht0 htt
    exact ⟨(hq.1 t ht0 htt).2.1,(hq.1 t ht0 htt).2.2⟩
  have hkept := actual_exterior_bit _ mask e he z hz hbit
  refine ⟨a',b',c',d',hab',hcd',?_,?_,?_,?_,?_,?_⟩
  · simpa only [corner_permute] using
      exterior_order_field_shared x src hx mask hr _ hG ord hord z hz hnp hkept a' c' hoa
  · simpa only [corner_permute] using
      exterior_order_field_shared x src hx mask hr _ hG ord hord z hz hnp hkept b' d' hob
  · rw [nominal_corner_table,nominal_corner_table]
    exact congrArg (lP (refP o) (srcN x) (layoutOf (refP o) (srcN x) e)) hla
  · rw [nominal_corner_table,nominal_corner_table]
    exact congrArg (lP (refP o) (srcN x) (layoutOf (refP o) (srcN x) e)) hlb
  · exact exterior_order_opposite_shared x src hx mask hr o q hq ord hord z hz hnp hkept
      a' b' c' d' hab' hcd' hoa hob
  · exact nominal_hinge_opposite (refP o) (srcN x) e (actual_footprint coeffHeight x src hx o href)
      hd z hz hnp a' b' c' d' hab' hcd' hla hlb

#print axioms exterior_order_opposite_shared
#print axioms actual_nominal_hinge
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
