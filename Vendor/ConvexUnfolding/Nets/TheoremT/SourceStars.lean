module

public import ConvexUnfolding.Nets.TheoremT.SourceDictionary

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source-star indices and literal endpoint corners

These identities connect the finite source curvature scan to the uniform
source fan. Only the four possible neighbors of one source are distinguished.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionG.SourcePatchLabels
open ConvexUnfolding.SectionJ.Development.SourceFlat
open SourceIncidence SourceReferenceSplice HistoryPlan

theorem source_prev_eq (i : Nat) : prevLabel i=DS.prevS (285+i) := by
  exact KP.srcPrev_eq i

theorem source_faceIdx_left (N i p : Nat) (hp : 2≤p) : KP.faceIdx N (p,0,285+i)=2*i := by
  simp only [KP.faceIdx,show ¬p=0 by omega,false_and,ite_false,ite_true]
  omega

theorem source_faceIdx_right (N i p : Nat) (hp : 2≤p) : KP.faceIdx N (1,p,285+i)=2*i+1 := by
  simp only [KP.faceIdx,show ¬(1:Nat)=0 by decide,false_and,ite_false,show ¬p=0 by omega]
  omega

theorem source_faceIdx_inverse (N i : Nat) (hi : i<N) (f : Labels)
    (hf : f∈incident (fullLabels N) (285+i)) :
    gen 2 285 N (KP.faceIdx N f)=f ∧ KP.faceIdx N f≤2*N := by
  rw [SSrc.incident_src N i hi] at hf
  have hp : 2≤SSrc.srcPrev i := (SSrc.srcPrev_bounds i).1
  change 2≤prevLabel i at hp
  change f∈currentStar (prevLabel i) (285+i) (N-1-i) at hf
  unfold currentStar at hf
  split at hf
  · have hl : i+1=N := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · rw [source_faceIdx_left N i _ hp,gen_left N i hi]
      exact ⟨rfl,by omega⟩
    · rw [source_faceIdx_right N i _ hp,gen_right N i hi]
      exact ⟨rfl,by omega⟩
    · have hb : KP.faceIdx N (0,1,285+i)=2*N := rfl
      rw [hb,gen_base N (by omega)]
      exact ⟨by congr 2; omega,by omega⟩
  · have hn : i+1<N := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · rw [source_faceIdx_left N i _ hp,gen_left N i hi]
      exact ⟨rfl,by omega⟩
    · rw [source_faceIdx_right N i _ hp,gen_right N i hi]
      exact ⟨rfl,by omega⟩
    · rw [show 285+i+1=285+(i+1) by omega,source_faceIdx_left N (i+1) _ (by omega),
        gen_left N (i+1) hn,prev_next]
      exact ⟨rfl,by omega⟩
    · rw [show 285+i+1=285+(i+1) by omega,source_faceIdx_right N (i+1) _ (by omega),
        gen_right N (i+1) hn,prev_next]
      exact ⟨rfl,by omega⟩

theorem source_neighbor_corners (N : Nat) (rest : Nat → Nat → Nat) (i : Nat) (hi : i<N)
    (w : Nat) (hw : w∈DS.nbS N (285+i)) :
    ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
      label N (DS.lfP N rest (285+i) w) a=285+i ∧
      label N (DS.lfP N rest (285+i) w) b=w ∧
      label N (DS.lfP N rest w (285+i)) c=285+i ∧
      label N (DS.lfP N rest w (285+i)) d=w := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := DS.star_faces N rest i hi
  unfold DS.nbS at hw
  split at hw
  · have hn : i+1<N := by omega
    obtain ⟨h7,h8⟩ := h7 hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · rw [h5,h6]
      refine ⟨2,0,2,1,by decide,by decide,?_,?_,?_,?_⟩
      all_goals simp [label,gen_left N i hi,gen_right N i hi,
        ConvexUnfolding.SectionJ.Labels.labelAt,source_prev_eq]
    · rw [h3,h1,ite_eq_left hn]
      refine ⟨0,1,2,1,by decide,by decide,?_,?_,?_,?_⟩
      all_goals simp [label,gen_left N i hi,gen_left N (i+1) hn,prev_next,
        ConvexUnfolding.SectionJ.Labels.labelAt]
    · rw [h7,h8]
      refine ⟨1,2,0,2,by decide,by decide,?_,?_,?_,?_⟩
      all_goals simp [label,gen_left N (i+1) hn,gen_right N (i+1) hn,prev_next,
        ConvexUnfolding.SectionJ.Labels.labelAt] <;> omega
    · rw [h2,h4,ite_eq_left hn]
      refine ⟨2,0,1,0,by decide,by decide,?_,?_,?_,?_⟩
      all_goals simp [label,gen_right N i hi,gen_right N (i+1) hn,prev_next,
        ConvexUnfolding.SectionJ.Labels.labelAt]
  · have hn : ¬i+1<N := by omega
    have he : 284+N=285+i := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · rw [h5,h6]
      refine ⟨2,0,2,1,by decide,by decide,?_,?_,?_,?_⟩
      all_goals simp [label,gen_left N i hi,gen_right N i hi,
        ConvexUnfolding.SectionJ.Labels.labelAt,source_prev_eq]
    · rw [h3,h1,ite_eq_right hn]
      refine ⟨2,0,2,1,by decide,by decide,?_,?_,?_,?_⟩
      all_goals simp [label,gen_base N (by omega),gen_left N i hi,he,
        ConvexUnfolding.SectionJ.Labels.labelAt]
    · rw [h2,h4,ite_eq_right hn]
      refine ⟨2,0,2,1,by decide,by decide,?_,?_,?_,?_⟩
      all_goals simp [label,gen_base N (by omega),gen_right N i hi,he,
        ConvexUnfolding.SectionJ.Labels.labelAt]

#print axioms source_faceIdx_inverse
#print axioms source_neighbor_corners
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
