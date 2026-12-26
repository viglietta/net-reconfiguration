module

public import ConvexUnfolding.Nets.Unfoldings.SourceField
public import ConvexUnfolding.Nets.TheoremT.SourceStrain

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Actual retained source-star gluing in the common frame
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI
  ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionI.Fib.CT ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionJ.TheoremT.SourcePhase

noncomputable section

theorem source_star_field_glue (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldGlued (Labels.recordInput x mask).length
      (DeterministicTreeChecker.parent (Labels.recordInput x mask))
      (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) U)
    (ord : Nat → Order)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k)
    (s t : Triangle Rat) (rest : Nat → Nat → Nat) (i : Nat) (hi : i<srcN x)
    (w : Nat) (hw : w∈DS.nbS (srcN x) (285+i)) (hK : ¬MC.Kmask (srcN x) mask (285+i) w) :
    let V := sourceFrameField s t x mask ord U
    sourceU (srcN x) V (DS.lfP (srcN x) rest (285+i) w) (285+i)=
      sourceU (srcN x) V (DS.lfP (srcN x) rest w (285+i)) (285+i) ∧
    sourceU (srcN x) V (DS.lfP (srcN x) rest (285+i) w) w=
      sourceU (srcN x) V (DS.lfP (srcN x) rest w (285+i)) w := by
  have hId := Labels.source_label_id x src hx mask rest [285+i] (by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    subst z
    omega)
  obtain ⟨p,hpl,hpe,hp,hfaces,hends⟩ := hId (285+i) (by simp) w hw
  have hbit : mask.getD p false=true := by
    cases hb : mask.getD p false
    · exact False.elim (hK ⟨p,hpl,hpe,hb⟩)
    · rfl
  obtain ⟨a,b,c,d,_,_,ha,hb,hc,hd⟩ := source_neighbor_corners (srcN x) rest i hi w hw
  obtain ⟨hf,hg⟩ := DS.lfP_src_face (srcN x) rest i hi w hw
  have hl : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      RT.labT (Labels.labelOfData (Labels.data x)) (Labels.mesh x) mask
        (Labels.faceInTree x mask f) ((ord f).index k)=SourceFlat.label (srcN x) f k := by
    intro f hff k
    rw [Labels.labT_eq_recordLabel x src hx mask hr _
      (TheoremT.full_face_tree_lt x src hx mask hr f (by unfold Ext.nFaces; omega))]
    exact hord f hff k
  have hla := (hl _ hf a).trans ha
  have hlb := (hl _ hf b).trans hb
  have hlc := (hl _ hg c).trans hc
  have hld := (hl _ hg d).trans hd
  have hgl : U (Labels.faceInTree x mask (DS.lfP (srcN x) rest (285+i) w))
        ((ord (DS.lfP (srcN x) rest (285+i) w)).index a)=
      U (Labels.faceInTree x mask (DS.lfP (srcN x) rest w (285+i)))
        ((ord (DS.lfP (srcN x) rest w (285+i))).index c) ∧
      U (Labels.faceInTree x mask (DS.lfP (srcN x) rest (285+i) w))
        ((ord (DS.lfP (srcN x) rest (285+i) w)).index b)=
      U (Labels.faceInTree x mask (DS.lfP (srcN x) rest w (285+i)))
        ((ord (DS.lfP (srcN x) rest w (285+i))).index d) := by
    rcases hends with hends|hends
    · apply retained_route_label_glue (Labels.mesh x) mask (Labels.mesh_valid x src hx) hr
        (Labels.labelOfData (Labels.data x)) U hU (actual_record_labels_injective x src hx mask hr)
        p hp hbit _ _ hfaces
      all_goals rw [← hends]; assumption
    · have hh := retained_route_label_glue (Labels.mesh x) mask (Labels.mesh_valid x src hx) hr
        (Labels.labelOfData (Labels.data x)) U hU (actual_record_labels_injective x src hx mask hr)
        p hp hbit _ _ hfaces _ _ _ _
        (by rw [← hends]; exact hlb) (by rw [← hends]; exact hla)
        (by rw [← hends]; exact hld) (by rw [← hends]; exact hlc)
      exact ⟨hh.2,hh.1⟩
  have hva := sourceU_corner (srcN x) (Val.srcN_pos x src hx)
    (sourceFrameField s t x mask ord U) _ hf a
  have hvb := sourceU_corner (srcN x) (Val.srcN_pos x src hx)
    (sourceFrameField s t x mask ord U) _ hf b
  have hvc := sourceU_corner (srcN x) (Val.srcN_pos x src hx)
    (sourceFrameField s t x mask ord U) _ hg c
  have hvd := sourceU_corner (srcN x) (Val.srcN_pos x src hx)
    (sourceFrameField s t x mask ord U) _ hg d
  rw [ha] at hva
  rw [hb] at hvb
  rw [hc] at hvc
  rw [hd] at hvd
  dsimp only
  rw [hva,hvb,hvc,hvd]
  exact ⟨congrArg (pullVector s t) hgl.1,congrArg (pullVector s t) hgl.2⟩

#print axioms source_star_field_glue
end
end ConvexUnfolding.SectionJ.Development
