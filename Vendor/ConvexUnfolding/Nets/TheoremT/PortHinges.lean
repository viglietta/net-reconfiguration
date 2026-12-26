module

public import ConvexUnfolding.Nets.TheoremT.PortRecordEdges
public import ConvexUnfolding.Nets.Unfoldings.SourceHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual port hinges with both source and exterior corner orders
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.CT
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

noncomputable section

theorem decoded_port_bit (N : Nat) (hN : 0<N) (e : W) (hd : decode N e=true)
    (i : Nat) (hi : i<3) : bit e (portIdx i)=true := by
  have h := (decode_sound N hN e hd).2.1 i hi
  rwa [port_eq N i hi] at h

theorem actual_port_bit (N : Nat) (hN : 0<N) (mask e : W)
    (he : extPart 2697 (extPos N) mask=e) (hd : decode N e=true)
    (i : Nat) (hi : i<3) : mask.getD (extPos N (portIdx i)) false=true := by
  have h := decoded_port_bit N hN e hd i hi
  rw [← he] at h
  unfold extPart at h
  rw [bit_ofFn _ _ (E0_port i hi).2] at h
  exact h

theorem port_order_hinges (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : ConvexUnfolding.SectionJ.Fib.RefTreeGeometry
      (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ordS ordE : Nat → Order)
    (hS : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ordS f).index k)=
        SourceFlat.label (srcN x) f k)
    (hE : ∀ f, f<1797 → ∀ k : Fin 3,
      Labels.recordLabel x mask (exteriorTreeFace x mask f) ((ordE f).index k)=
        Labels.labelAt ((extFaces (srcN x)).getD f (0,0,0)) k)
    (e : W) (hd : decode (srcN x) e=true) (i : Nat) (hi : i<3)
    (hb : mask.getD (extPos (srcN x) (portIdx i)) false=true) :
    let f := portFace (srcN x) i
    let g := bridgeFace i
    let Qs := permute (ordS f) (q (Labels.faceInTree x mask f))
    let Qe := permute (ordE g) (q (exteriorTreeFace x mask g))
    let Ps := SourceFlat.face (srcN x) (refP o) f
    let Pe := nominalLayout (refP o) (srcN x) e g
    ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
      corner Qs a=corner Qe c ∧ corner Qs b=corner Qe d ∧
      corner Ps a=corner Pe c ∧ corner Ps b=corner Pe d ∧
      Opposite (corner Qs a) (corner Qs b)
        (corner Qs (remaining a b)) (corner Qe (remaining c d)) ∧
      Opposite (corner Ps a) (corner Ps b)
        (corner Ps (remaining a b)) (corner Pe (remaining c d)) := by
  have hN := Val.srcN_pos x src hx
  have hf := (source_port_labels (srcN x) hN i hi).1
  have hg : bridgeFace i<1797 := Nat.lt_trans (port_faces_upper i hi) (by decide)
  obtain ⟨a,b,c,d,hab,hcd,ha,hb',hc,hd',ho⟩ := reference_port_hinge coeffHeight x src hx o href e hd i hi
  obtain ⟨he,heq,hfaces⟩ := port_record_edge x src hx mask i hi
  have hls : ∀ k : Fin 3,
      RT.labT (Labels.labelOfData (Labels.data x)) (Labels.mesh x) mask
        (Labels.faceInTree x mask (portFace (srcN x) i)) ((ordS (portFace (srcN x) i)).index k)=
        SourceFlat.label (srcN x) (portFace (srcN x) i) k := by
    intro k
    rw [Labels.labT_eq_recordLabel x src hx mask hr _
      (full_face_tree_lt x src hx mask hr _ (by unfold nFaces; omega))]
    exact hS _ hf k
  have hle : ∀ k : Fin 3,
      RT.labT (Labels.labelOfData (Labels.data x)) (Labels.mesh x) mask
        (exteriorTreeFace x mask (bridgeFace i)) ((ordE (bridgeFace i)).index k)=
        Labels.labelAt (portLabels i) k := by
    intro k
    rw [Labels.labT_eq_recordLabel x src hx mask hr _ (exterior_tree_lt x src hx mask hr _ hg),
      hE _ hg k,port_exterior_labels _ i hi]
  have hla := (hls a).trans ha
  have hlb := (hls b).trans hb'
  have hlc := (hle c).trans hc
  have hld := (hle d).trans hd'
  rw [← heq] at hla hlb hlc hld
  have hG : FieldGlued (trF (Labels.mesh x) mask)
      (DeterministicTreeChecker.parent (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.left (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.right (trIn (Labels.mesh x) mask))
      (fun i k => corner (q i) k) := by
    intro t ht0 htt
    exact ⟨(hq.1 t ht0 htt).2.1,(hq.1 t ht0 htt).2.2⟩
  have hgl := retained_route_label_glue (Labels.mesh x) mask (Labels.mesh_valid x src hx) hr
    (Labels.labelOfData (Labels.data x)) (fun i k => corner (q i) k) hG
    (actual_record_labels_injective x src hx mask hr) _ he hb _ _ hfaces _ _ _ _ hla hlb hlc hld
  have hop := retained_route_label_opposite (Labels.mesh x) mask (Labels.mesh_valid x src hx) hr
    (Labels.labelOfData (Labels.data x)) q hq.1 hq.2.2
    (actual_record_labels_injective x src hx mask hr) _ he hb _ _ hfaces _ _ _ _ hla hlb hlc hld
  have hpc : ∀ k : Fin 3, corner (nominalLayout (refP o) (srcN x) e (bridgeFace i)) k=
      refP o (Labels.labelAt (portLabels i) k) := by
    intro k
    rw [upper_nominal_corner _ _ _ (bridgeFace i) (port_faces_upper i hi) k,port_exterior_labels _ i hi]
  refine ⟨a,b,c,d,hab,hcd,?_,?_,?_,?_,?_,?_⟩
  · simpa only [corner_permute] using hgl.1
  · simpa only [corner_permute] using hgl.2
  · rw [SourceFlat.corner_face,hpc,ha,hc]
  · rw [SourceFlat.corner_face,hpc,hb',hd']
  · simpa only [corner_permute,index_remaining _ _ _ hab,index_remaining _ _ _ hcd] using hop
  · rw [SourceFlat.corner_face,SourceFlat.corner_face,ha,hb']
    exact ho

#print axioms actual_port_bit
#print axioms port_order_hinges
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
