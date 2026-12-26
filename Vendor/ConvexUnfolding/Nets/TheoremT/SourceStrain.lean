module

public import ConvexUnfolding.Nets.TheoremT.SourceStars
public import ConvexUnfolding.Nets.Tables.H1AffineCurvature
public import ConvexUnfolding.Nets.Tables.NominalHinge

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source curvature hypotheses follow from the actual corner strain

The label field is the inherited `CT.uOf`; no new field witness is introduced.
Every source-edge gradient component and decomposition is derived from the
literal fan labels, the height interpolation, and zero-normalized strain.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionG.SourcePatchLabels
open ConvexUnfolding.SectionJ.Development.SourceFlat

theorem source_labels_distinct (N : Nat) (hN : 0<N) (F : Nat) (hF : F≤2*N) :
    label N F 0≠label N F 1 ∧ label N F 1≠label N F 2 ∧ label N F 0≠label N F 2 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    simp only [label,ConvexUnfolding.SectionJ.Labels.labelAt]
    unfold gen
    repeat' split
    all_goals dsimp only at *; omega

def sourceU (N : Nat) (V : Nat → Fin 3 → Point Rat) : Nat → Nat → Point Rat :=
  CT.uOf (label N) V

theorem sourceU_corner (N : Nat) (hN : 0<N) (V : Nat → Fin 3 → Point Rat)
    (F : Nat) (hF : F≤2*N) (k : Fin 3) : sourceU N V F (label N F k)=V F k :=
  CT.uOf_corner (label N) V F (source_labels_distinct N hN F hF) k

def sourceGradient (N : Nat) (P : Nat → Point Rat) (H : Nat → Rat) (F : Nat) : Point Rat :=
  Ext.gradient P H (gen 2 285 N F)

def sourceRotation (N : Nat) (P : Nat → Point Rat) (H : Nat → Rat)
    (V : Nat → Fin 3 → Point Rat) (F : Nat) : Rat :=
  SectionJ.Fib.strainRotation (face N P F) (V F) (sourceGradient N P H F)

theorem source_gradient_dot (N : Nat) (P : Nat → Point Rat) (H : Nat → Rat)
    (F : Nat) (hF : Nondegenerate (face N P F)) (k l : Fin 3) :
    dot (sourceGradient N P H F) (sub (corner (face N P F) l) (corner (face N P F) k))=
      H (label N F l)-H (label N F k) := by
  have hd : Ext.det2 (Ext.sub2 (P (gen 2 285 N F).2.1) (P (gen 2 285 N F).1))
      (Ext.sub2 (P (gen 2 285 N F).2.2) (P (gen 2 285 N F).1))≠0 := hF
  have h := HGT.gradient_dot_corners P H (gen 2 285 N F) hd k.val l.val k.isLt l.isLt
  simpa only [sourceGradient,corner_face,label,ConvexUnfolding.SectionJ.Labels.labelAt,
    HGT.corner,Ext.dot2,Ext.sub2,dot,sub] using h

theorem source_field_decomposition (N : Nat) (P : Nat → Point Rat) (H : Nat → Rat)
    (V : Nat → Fin 3 → Point Rat)
    (hnd : ∀ F, F≤2*N → Nondegenerate (face N P F))
    (hs : FieldStrain (2*N+1) (face N P) (fun F k => H (label N F k)) 0 V)
    (F : Nat) (hF : F≤2*N) (k l : Fin 3) :
    sub (V F l) (V F k)=
      add (smul (dot (sourceGradient N P H F)
          (sub (corner (face N P F) l) (corner (face N P F) k))/2) (sourceGradient N P H F))
        (smul (sourceRotation N P H V F)
          (J (sub (corner (face N P F) l) (corner (face N P F) k)))) :=
  SectionJ.Fib.field_strain_difference (2*N+1) (face N P) (fun F k => H (label N F k))
    V (sourceGradient N P H) (fun F hF => hnd F (by omega)) hs
    (fun F hF => source_gradient_dot N P H F (hnd F (by omega))) F (by omega) k l

theorem source_neighbor_sq (N : Nat) (P : Nat → Point Rat)
    (hnd : ∀ F, F≤2*N → Nondegenerate (face N P F))
    (rest : Nat → Nat → Nat) (i : Nat) (hi : i<N)
    (w : Nat) (hw : w∈DS.nbS N (285+i)) : sq (sub (P w) (P (285+i)))≠0 := by
  obtain ⟨a,b,c,d,hab,_,ha,hb,_,_⟩ := source_neighbor_corners N rest i hi w hw
  have hF := (DS.lfP_src_face N rest i hi w hw).1
  have h := hingeView_nondegenerate (face N P (DS.lfP N rest (285+i) w)) a b hab (hnd _ hF)
  have hn := hinge_length_nonzero _ _ _ h
  simpa only [hingeView,corner_face,ha,hb] using hn

theorem source_edge_gradient (N : Nat) (P : Nat → Point Rat) (H : Nat → Rat)
    (hnd : ∀ F, F≤2*N → Nondegenerate (face N P F))
    (rest : Nat → Nat → Nat) (i : Nat) (hi : i<N)
    (w : Nat) (hw : w∈DS.nbS N (285+i)) (F : Nat)
    (hF : F=DS.lfP N rest (285+i) w ∨ F=DS.lfP N rest w (285+i)) :
    dot (sourceGradient N P H F) (sub (P w) (P (285+i)))=H w-H (285+i) := by
  obtain ⟨a,b,c,d,_,_,ha,hb,hc,hd⟩ := source_neighbor_corners N rest i hi w hw
  obtain ⟨hFa,hFb⟩ := DS.lfP_src_face N rest i hi w hw
  rcases hF with rfl|rfl
  · have h := source_gradient_dot N P H _ (hnd _ hFa) a b
    simpa only [corner_face,ha,hb] using h
  · have h := source_gradient_dot N P H _ (hnd _ hFb) c d
    simpa only [corner_face,hc,hd] using h

theorem source_edge_decomposition (N : Nat) (hN : 0<N) (P : Nat → Point Rat) (H : Nat → Rat)
    (V : Nat → Fin 3 → Point Rat)
    (hnd : ∀ F, F≤2*N → Nondegenerate (face N P F))
    (hs : FieldStrain (2*N+1) (face N P) (fun F k => H (label N F k)) 0 V)
    (rest : Nat → Nat → Nat) (i : Nat) (hi : i<N)
    (w : Nat) (hw : w∈DS.nbS N (285+i)) (F : Nat)
    (hF : F=DS.lfP N rest (285+i) w ∨ F=DS.lfP N rest w (285+i)) :
    sub (sourceU N V F w) (sourceU N V F (285+i))=
      add (smul (dot (sourceGradient N P H F) (sub (P w) (P (285+i)))/2)
          (sourceGradient N P H F))
        (smul (sourceRotation N P H V F) (J (sub (P w) (P (285+i))))) := by
  obtain ⟨a,b,c,d,_,_,ha,hb,hc,hd⟩ := source_neighbor_corners N rest i hi w hw
  obtain ⟨hFa,hFb⟩ := DS.lfP_src_face N rest i hi w hw
  have he : ∀ F, F≤2*N → ∀ a b : Fin 3,
      label N F a=285+i → label N F b=w →
      sub (sourceU N V F w) (sourceU N V F (285+i))=
        add (smul (dot (sourceGradient N P H F) (sub (P w) (P (285+i)))/2)
            (sourceGradient N P H F))
          (smul (sourceRotation N P H V F) (J (sub (P w) (P (285+i))))) := by
    intro F hFF a b ha hb
    have hu := sourceU_corner N hN V F hFF a
    have hv := sourceU_corner N hN V F hFF b
    rw [ha] at hu
    rw [hb] at hv
    rw [hu,hv]
    have hh := source_field_decomposition N P H V hnd hs F hFF a b
    simpa only [corner_face,ha,hb] using hh
  rcases hF with rfl|rfl
  · exact he _ hFa a b ha hb
  · exact he _ hFb c d hc hd

theorem source_gradients_compatible (N : Nat) (P : Nat → Point Rat) (H : Nat → Rat)
    (hnd : ∀ F, F≤2*N → Nondegenerate (face N P F))
    (rest : Nat → Nat → Nat) (i : Nat) (hi : i<N)
    (w : Nat) (hw : w∈DS.nbS N (285+i)) :
    dot (sourceGradient N P H (DS.lfP N rest (285+i) w)) (sub (P w) (P (285+i)))=
      dot (sourceGradient N P H (DS.lfP N rest w (285+i))) (sub (P w) (P (285+i))) :=
  (source_edge_gradient N P H hnd rest i hi w hw _ (Or.inl rfl)).trans
    (source_edge_gradient N P H hnd rest i hi w hw _ (Or.inr rfl)).symm

#print axioms source_field_decomposition
#print axioms source_edge_decomposition
#print axioms source_gradients_compatible
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
