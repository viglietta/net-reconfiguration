module

public import ConvexUnfolding.Nets.Tables.SaturationGuardReach
public import ConvexUnfolding.Nets.TheoremT.ExteriorSideGap
public import ConvexUnfolding.Nets.TheoremT.ExteriorHinges
public import ConvexUnfolding.Nets.Unfoldings.GraphRigidity

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

All developed triangles of an internally connected guard admit one rigid
placement relative to their original footprint. The argument uses only
retained edges inside that guard and applies to either surface.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.H1Cert ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.ExteriorTest.DecodePython
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionG.ReachTools ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionI.Fib.CT (trF trIn)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

def h1RawTriangle (p : Nat → Q2) (N f : Nat) : Triangle Rat :=
  let t := externalFace N f
  ⟨p t.1,p t.2.1,p t.2.2⟩

theorem h1_raw_corner (p : Nat → Q2) (N f : Nat) (k : Fin 3) :
    corner (h1RawTriangle p N f) k = p (Labels.labelAt (externalFace N f) k) := by
  rcases fin3_cases k with rfl|rfl|rfl <;> rfl

theorem h1_raw_orientation (p : Nat → Q2) (N : Nat) (hp : FootprintAt p N) (f : Nat) (hf : f<1797) :
    let t := h1RawTriangle p N f
    if f<561 then 0<orient t.a t.b t.c else orient t.a t.b t.c<0 := by
  intro t
  have ha := ConvexUnfolding.SectionK.ExteriorGrid.literal_corner p N hp f hf 0
  have hb := ConvexUnfolding.SectionK.ExteriorGrid.literal_corner p N hp f hf 1
  have hc := ConvexUnfolding.SectionK.ExteriorGrid.literal_corner p N hp f hf 2
  change t.a=fpPt (F0 f).1 at ha
  change t.b=fpPt (F0 f).2.1 at hb
  change t.c=fpPt (F0 f).2.2 at hc
  rw [ha,hb,hc]
  have hok := faceOK_at f hf
  change Ext.faceOK f (F0 f)=true at hok
  rcases ht : F0 f with ⟨a,b,c⟩
  rw [ht] at hok
  simp only [Ext.faceOK,Bool.and_eq_true,decide_eq_true_eq] at hok
  by_cases hu : f<561
  · simp only [if_pos hu,decide_eq_true_eq] at hok ⊢
    exact fpPt_det_pos a b c hok.1.1.1 hok.1.1.2 hok.1.2 hok.2
  · simp only [if_neg hu,decide_eq_true_eq] at hok ⊢
    change det2 (sub2 (fpPt b) (fpPt a)) (sub2 (fpPt c) (fpPt a))<0
    have h := fpPt_det_neg a b c hok.1.1.1 hok.1.1.2 hok.1.2 hok.2
    grind only

set_option maxRecDepth 8192 in
theorem h1_guard_side_check : ∀ j : Fin 13, (localGuard j.val).all
    (fun f => decide (f<561) == decide (j.val<4))=true := by decide +kernel

theorem h1_guard_footprint_side (j f : Nat) (hj : j<13) (hf : f∈localGuard j) :
    f<561 ↔ j<4 := by
  have h := List.all_eq_true.mp (h1_guard_side_check ⟨j,hj⟩) f hf
  simpa using h

private theorem h1_raw_hinge (p : Nat → Q2) (N : Nat) (hp : FootprintAt p N)
    (z j : Nat) (hz : z<2697) (hj : j<13) (hnp : isPortB (E0 z)=false)
    (h1 : (I0 z).1∈localGuard j) (h2 : (I0 z).2∈localGuard j)
    (a b c d : Fin 3) (hab : a≠b) (hcd : c≠d)
    (ha : Labels.labelAt (externalFace N (I0 z).1) a=Labels.labelAt (externalFace N (I0 z).2) c)
    (hb : Labels.labelAt (externalFace N (I0 z).1) b=Labels.labelAt (externalFace N (I0 z).2) d) :
    let P := h1RawTriangle p N
    Opposite (corner (P (I0 z).1) a) (corner (P (I0 z).1) b)
      (corner (P (I0 z).1) (remaining a b)) (corner (P (I0 z).2) (remaining c d)) := by
  intro P
  have hs := exterior_sign_shared N z hz hnp a b c d hab hcd ha hb
  have hqa : corner (P (I0 z).1) a=corner (P (I0 z).2) c := by
    rw [h1_raw_corner,h1_raw_corner,ha]
  have hqb : corner (P (I0 z).1) b=corner (P (I0 z).2) d := by
    rw [h1_raw_corner,h1_raw_corner,hb]
  have h0 := orient_cornerSign (P (I0 z).1) a b hab
  have h0' := orient_cornerSign (P (I0 z).2) c d hcd
  rw [← hqa,← hqb] at h0'
  have hp1 := h1_raw_orientation p N hp (I0 z).1 (localGuard_bound j hj _ h1)
  have hp2 := h1_raw_orientation p N hp (I0 z).2 (localGuard_bound j hj _ h2)
  have hsu := h1_guard_footprint_side j _ hj h1
  have hsv := h1_guard_footprint_side j _ hj h2
  unfold Opposite
  rw [h0,h0']
  by_cases hu : j<4 <;> cases hsa : cornerSense a b <;> cases hsb : cornerSense c d
  all_goals simp only [hsu,hsv,hu,↓reduceIte,cornerSign,hsa,hsb,Bool.false_eq_true] at hs hp1 hp2 ⊢
  all_goals grind only

noncomputable section
theorem h1_guard_placement (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (ho : Con.reference coeffHeight x=some o)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (j : Nat) (hj : j<13) (hc : GuardConnected (srcN x) mask j) :
    let P := h1RawTriangle (refP o) (srcN x)
    let Q := fun f => permute (ord f) (q (exteriorTreeFace x mask f))
    let root := guardOff j
    Nondegenerate (P root) ∧ RootGram (P root) (Q root) ∧ ∀ f ∈ localGuard j,
      Q f=mapTriangle (normalize (P root) (Q root)) (P f) := by
  intro P Q root
  let N := srcN x
  let e := extPart 2697 (extPos N) mask
  let G := Adj (pySel e (localGuard j))
  have hgt := (guard_slices_checked ⟨j,hj⟩).1
  change localGuard j=List.range' (guardOff j) 137 at hgt
  have first : root∈localGuard j := by
    rw [hgt,List.mem_range'_1]
    dsimp only [root]
    omega
  have hr0 := localGuard_bound j hj root first
  have hp := actual_footprint coeffHeight x src hx o ho
  have hn : Nondegenerate (P root) := by
    have hh := h1_raw_orientation (refP o) N hp root hr0
    change orient (P root).a (P root).b (P root).c ≠ 0
    split at hh <;> grind only
  have hm (f : Nat) (hf : f<1797) (k l : Fin 3) :
      sq (sub (corner (Q f) l) (corner (Q f) k))=sq (sub (corner (P f) l) (corner (P f) k)) := by
    rw [corner_permute,corner_permute,hq.2.1 _ (exterior_tree_lt x src hx mask hr f hf)]
    change sq (sub (refP o (Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ord f).index l)))
      (refP o (Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ord f).index k))))=_
    rw [hord f hf l,hord f hf k,h1_raw_corner,h1_raw_corner]
    rfl
  refine ⟨hn,rootGram_of_corner_metrics _ _ (hm root hr0),?_⟩
  have hconn := (guard_connected_iff_decoder_connected N (Val.srcN_pos x src hx) mask j hj).mp hc
  intro f hf
  apply hinge_graph_normalize 1797 G Q P root hr0 hn hm _ f (hconn root first f hf)
  intro a b h
  have edge : ∃ z, z<2697 ∧ bit e z=true ∧ isPortB (E0 z)=false ∧
      (I0 z).1∈localGuard j ∧ (I0 z).2∈localGuard j ∧ Joins (I0 z) a b := by
    rcases h with h|h
    · obtain ⟨z,hz,hb,hn',hf',hg',eq⟩ := (pySel_edge_indices _ _ _).mp h
      exact ⟨z,hz,hb,hn',hf',hg',Or.inl ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩⟩
    · obtain ⟨z,hz,hb,hn',hf',hg',eq⟩ := (pySel_edge_indices _ _ _).mp h
      exact ⟨z,hz,hb,hn',hf',hg',Or.inr ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩⟩
  obtain ⟨z,hz,hbit,hnp,ha,hb,heq⟩ := edge
  have hk := actual_exterior_bit N mask e rfl z hz hbit
  obtain ⟨i,k,l,m,hik,hlm,h1,h2,h3,h4⟩ := exterior_edge_corners N z hz hnp
  have hU : FieldGlued (trF (Labels.mesh x) mask)
      (DeterministicTreeChecker.parent (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.left (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.right (trIn (Labels.mesh x) mask)) (fun f c => corner (q f) c) := by
    intro y hy hY
    exact ⟨(hq.1 y hy hY).2.1,(hq.1 y hy hY).2.2⟩
  have q1 : corner (Q (I0 z).1) i=corner (Q (I0 z).2) l := by
    simpa only [Q,corner_permute] using exterior_order_field_shared x src hx mask hr _ hU ord hord
      z hz hnp hk i l (h1.trans h3.symm)
  have q2 : corner (Q (I0 z).1) k=corner (Q (I0 z).2) m := by
    simpa only [Q,corner_permute] using exterior_order_field_shared x src hx mask hr _ hU ord hord
      z hz hnp hk k m (h2.trans h4.symm)
  have p1 : corner (P (I0 z).1) i=corner (P (I0 z).2) l := by
    rw [h1_raw_corner,h1_raw_corner]; exact congrArg (refP o) (h1.trans h3.symm)
  have p2 : corner (P (I0 z).1) k=corner (P (I0 z).2) m := by
    rw [h1_raw_corner,h1_raw_corner]; exact congrArg (refP o) (h2.trans h4.symm)
  have hqo := exterior_order_opposite_shared x src hx mask hr o q hq ord hord z hz hnp hk
    i k l m hik hlm (h1.trans h3.symm) (h2.trans h4.symm)
  have hpo := h1_raw_hinge (refP o) N hp z j hz hj hnp ha hb i k l m hik hlm
    (h1.trans h3.symm) (h2.trans h4.symm)
  rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨localGuard_bound j hj _ hb,i,k,l,m,hlm,q1,q2,p1,p2,?_,?_⟩
    · simpa only [←q1,←q2] using hqo
    · simpa only [←p1,←p2] using hpo
  · exact ⟨localGuard_bound j hj _ ha,l,m,i,k,hik,q1.symm,q2.symm,p1.symm,p2.symm,
      opposite_symm _ _ _ _ hqo,opposite_symm _ _ _ _ hpo⟩
end
end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_guard_placement
