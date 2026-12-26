module

public import ConvexUnfolding.Nets.TheoremT.ModelSelector
public import ConvexUnfolding.Nets.TheoremT.TableGeometry
public import ConvexUnfolding.Nets.Unfoldings.SourcePlacement
public import ConvexUnfolding.Nets.Tables.NominalFieldFormula
public import ConvexUnfolding.Nets.TheoremT.ActualSourceRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The three actual source-to-exterior port hinges

Only three literal face triples are checked. Their placement and opposite
sides follow from the uniform source orientation and the inherited decoded
layout orientation, for the same fixed reference output.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Development.SourceFlat ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchLabels
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

def portLabels (i : Nat) : Nat × Nat × Nat :=
  if i=0 then (0,4,1) else if i=1 then (1,6,2) else (2,9,0)

set_option maxRecDepth 4096 in
theorem port_labels_checked :
    extFaces0.getD (bridgeFace 0) (0,0,0)=portLabels 0 ∧
    extFaces0.getD (bridgeFace 1) (0,0,0)=portLabels 1 ∧
    extFaces0.getD (bridgeFace 2) (0,0,0)=portLabels 2 := by decide +kernel

theorem port_exterior_labels (N i : Nat) (hi : i<3) :
    (extFaces N).getD (bridgeFace i) (0,0,0)=portLabels i := by
  have hq : bridgeFace i<1797 := by have := port_faces_upper i hi; exact Nat.lt_trans this (by decide)
  rw [extFaces_getD N _ hq]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rw [port_labels_checked.1]
    simp [portLabels,HistoryPlan.mapLabels,sh_small]
  · rw [port_labels_checked.2.1]
    simp [portLabels,HistoryPlan.mapLabels,sh_small]
  · rw [port_labels_checked.2.2]
    simp [portLabels,HistoryPlan.mapLabels,sh_small]

theorem upper_nominal_corner (P : Nat → Q2) (N : Nat) (e : W) (q : Nat) (hq : q<561) (k : Fin 3) :
    corner (nominalLayout P N e q) k=
      P (ConvexUnfolding.SectionJ.Labels.labelAt ((extFaces N).getD q (0,0,0)) k) := by
  rw [nominalLayout_corner]
  have hl := upper_face_layout P N e q (upper_not_in_parts N e q hq)
  rw [hl]
  have hke : HGT.corner ((extFaces N).getD q (0,0,0)) k.val=
      ConvexUnfolding.SectionJ.Labels.labelAt ((extFaces N).getD q (0,0,0)) k := rfl
  rw [hke]
  have hv := X1H.orig_lt N q (by omega) _ (labelAt_mem ((extFaces N).getD q (0,0,0)) k)
  simp only [lP,lpt,hv,ite_true]

theorem port_nominal_triangle (P : Nat → Q2) (N : Nat) (e : W) (i : Nat) (hi : i<3) :
    nominalLayout P N e (bridgeFace i)=
      ⟨P (portLabels i).1,P (portLabels i).2.1,P (portLabels i).2.2⟩ := by
  have h : ∀ k : Fin 3, corner (nominalLayout P N e (bridgeFace i)) k=
      P (ConvexUnfolding.SectionJ.Labels.labelAt (portLabels i) k) := by
    intro k
    rw [upper_nominal_corner P N e (bridgeFace i) (port_faces_upper i hi) k,port_exterior_labels N i hi]
  apply ConvexUnfolding.SectionJ.Development.triangle_eq_of_hinge_corners _ _ 0 1 (by decide)
  · exact h 0
  · exact h 1
  · exact h 2

theorem nominal_layout_positive (P : Nat → Q2) (N : Nat) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (q : Nat) (hq : q<1797) :
    0<orient (nominalLayout P N e q).a (nominalLayout P N e q).b
      (nominalLayout P N e q).c := by
  have h := layout_det_pos P N e hP hd q hq
  simpa only [layoutTri,triList,List.map_cons,List.map_nil,List.getD_cons_zero,
    List.getD_cons_succ,nominalLayout,orient,det2,sub2] using h

theorem source_port_labels (N : Nat) (hN : 0<N) (i : Nat) (hi : i<3) :
    portFace N i≤2*N ∧ ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
      label N (portFace N i) a=(portEdge i).1 ∧ label N (portFace N i) b=(portEdge i).2 ∧
      ConvexUnfolding.SectionJ.Labels.labelAt (portLabels i) c=(portEdge i).1 ∧
      ConvexUnfolding.SectionJ.Labels.labelAt (portLabels i) d=(portEdge i).2 := by
  have g0 : gen 2 285 N 0=(2,0,285) := by simpa [prevLabel] using gen_left N 0 hN
  have g1 : gen 2 285 N 1=(1,2,285) := by simpa [prevLabel] using gen_right N 0 hN
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · refine ⟨by simp [portFace],0,1,0,2,by decide,by decide,?_,?_,rfl,rfl⟩
    all_goals simp [label,portFace,gen_base N hN,ConvexUnfolding.SectionJ.Labels.labelAt,portEdge]
  · refine ⟨by simp [portFace]; omega,0,1,0,2,by decide,by decide,?_,?_,rfl,rfl⟩
    all_goals simp [label,portFace,g1,ConvexUnfolding.SectionJ.Labels.labelAt,portEdge]
  · refine ⟨by simp [portFace],1,0,2,0,by decide,by decide,?_,?_,rfl,rfl⟩
    all_goals simp [label,portFace,g0,ConvexUnfolding.SectionJ.Labels.labelAt,portEdge]

/-- Source and exterior port faces are opposite in the literal flat model. -/
theorem reference_port_hinge (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (e : W) (hd : decode (srcN x) e=true)
    (i : Nat) (hi : i<3) :
    ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
      label (srcN x) (portFace (srcN x) i) a=(portEdge i).1 ∧
      label (srcN x) (portFace (srcN x) i) b=(portEdge i).2 ∧
      ConvexUnfolding.SectionJ.Labels.labelAt (portLabels i) c=(portEdge i).1 ∧
      ConvexUnfolding.SectionJ.Labels.labelAt (portLabels i) d=(portEdge i).2 ∧
      Opposite (refP o (portEdge i).1) (refP o (portEdge i).2)
        (corner (face (srcN x) (refP o) (portFace (srcN x) i)) (remaining a b))
        (corner (nominalLayout (refP o) (srcN x) e (bridgeFace i)) (remaining c d)) := by
  have hN := Val.srcN_pos x src hx
  have hs := reference_source_positive H x src hx o href (portFace (srcN x) i)
    (source_port_labels (srcN x) hN i hi).1
  have ht := nominal_layout_positive (refP o) (srcN x) e (actual_footprint H x src hx o href) hd
    (bridgeFace i) (by have h := port_faces_upper i hi; change bridgeFace i<561 at h; omega)
  rw [port_nominal_triangle _ _ _ i hi] at ht ⊢
  have hm := Rat.mul_pos hs ht
  have g0 : gen 2 285 (srcN x) 0=(2,0,285) := by simpa [prevLabel] using gen_left (srcN x) 0 hN
  have g1 : gen 2 285 (srcN x) 1=(1,2,285) := by simpa [prevLabel] using gen_right (srcN x) 0 hN
  have f0 : face (srcN x) (refP o) 0=⟨refP o 2,refP o 0,refP o 285⟩ := by
    simpa [prevLabel] using face_left (srcN x) (refP o) 0 hN
  have f1 : face (srcN x) (refP o) 1=⟨refP o 1,refP o 2,refP o 285⟩ := by
    simpa [prevLabel] using face_right (srcN x) (refP o) 0 hN
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · refine ⟨0,1,0,2,by decide,by decide,?_,?_,rfl,rfl,?_⟩
    · simp [label,portFace,gen_base _ hN,ConvexUnfolding.SectionJ.Labels.labelAt,portEdge]
    · simp [label,portFace,gen_base _ hN,ConvexUnfolding.SectionJ.Labels.labelAt,portEdge]
    · simp only [portFace,ite_true,face_base _ _ hN,portLabels,portEdge,corner,remaining] at hs ht hm ⊢
      unfold Opposite orient at *
      grind
  · refine ⟨0,1,0,2,by decide,by decide,?_,?_,rfl,rfl,?_⟩
    · simp [label,portFace,g1,ConvexUnfolding.SectionJ.Labels.labelAt,portEdge]
    · simp [label,portFace,g1,ConvexUnfolding.SectionJ.Labels.labelAt,portEdge]
    · simp only [portFace,show ¬(1:Nat)=0 by decide,ite_false,ite_true,
        f1,portLabels,portEdge,corner,remaining] at hs ht hm ⊢
      unfold Opposite orient at *
      grind
  · refine ⟨1,0,2,0,by decide,by decide,?_,?_,rfl,rfl,?_⟩
    · simp [label,portFace,g0,ConvexUnfolding.SectionJ.Labels.labelAt,portEdge]
    · simp [label,portFace,g0,ConvexUnfolding.SectionJ.Labels.labelAt,portEdge]
    · simp only [portFace,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,ite_false,
        f0,portLabels,portEdge,corner,remaining] at hs ht hm ⊢
      unfold Opposite orient at *
      grind

#print axioms port_labels_checked
#print axioms reference_port_hinge
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
