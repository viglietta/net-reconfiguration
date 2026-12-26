module

public import ConvexUnfolding.Nets.Unfoldings.SourceFanFlat
public import ConvexUnfolding.Nets.Labels.LabelId
public import ConvexUnfolding.Nets.Labels.FacetOrders

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact endpoint labels for the flat source hinges
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceFlat

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionG.SourcePatchLabels
  ConvexUnfolding.SectionG.SourcePatchDual
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def label (N f : Nat) (k : Fin 3) : Nat := Labels.labelAt (gen 2 285 N f) k

theorem corner_face (N : Nat) (P : Nat → Point Rat) (f : Nat) (k : Fin 3) :
    corner (face N P f) k=P (label N f k) := by
  rcases fin3_cases k with rfl|rfl|rfl <;> rfl

theorem gen_left (N i : Nat) (hi : i<N) :
    gen 2 285 N (2*i)=(prevLabel i,0,285+i) := by
  simp only [gen,show 2*i≠2*N by omega,ite_false,show (2*i)%2=0 by omega,ite_true,
    show (2*i)/2=i by omega]
  unfold prevLabel
  split <;> simp_all <;> omega

theorem gen_right (N i : Nat) (hi : i<N) :
    gen 2 285 N (2*i+1)=(1,prevLabel i,285+i) := by
  simp only [gen,show 2*i+1≠2*N by omega,ite_false,
    show ¬(2*i+1)%2=0 by omega,show (2*i+1)/2=i by omega]
  unfold prevLabel
  split <;> simp_all <;> omega

theorem gen_base (N : Nat) (hN : 0<N) : gen 2 285 N (2*N)=(0,1,284+N) := by
  simp only [gen,ite_true,show N≠0 by omega,ite_false]
  congr 2 <;> omega

theorem edge_rung (i : Nat) : srcEdge (3*i)=(prevLabel i,285+i) := by
  rw [srcEdge_explicit]
  simp only [show (3*i)%3=0 by omega,ite_true,show (3*i)/3=i by omega,prevLabel]

theorem edge_left (i : Nat) : srcEdge (3*i+1)=(0,285+i) := by
  rw [srcEdge_explicit]
  simp [show ¬(3*i+1)%3=0 by omega,show (3*i+1)%3=1 by omega,
    show (3*i+1)/3=i by omega]

theorem edge_right (i : Nat) : srcEdge (3*i+2)=(1,285+i) := by
  rw [srcEdge_explicit]
  simp only [show ¬(3*i+2)%3=0 by omega,show ¬(3*i+2)%3=1 by omega,ite_false,
    show (3*i+2)/3=i by omega]

theorem hinge_labelled (N : Nat) (P : Nat → Point Rat)
    (h0 : P 0=(0,0)) (h1 : P 1=(1,0))
    (hd : ∀ i, i<N → ∃ u v : Rat, P (prevLabel i)=(1/2,u) ∧
      P (285+i)=(1/2,v) ∧ 0<v ∧ v<u)
    (i k : Nat) (hi : i<N) (hk : k<3) :
    let f := (patchEnds N i k).1
    let g := (patchEnds N i k).2
    ∃ a b c d : Fin 3, a≠b ∧ c≠d ∧
      label N f a=(srcEdge (3*i+k)).1 ∧ label N f b=(srcEdge (3*i+k)).2 ∧
      label N g c=(srcEdge (3*i+k)).1 ∧ label N g d=(srcEdge (3*i+k)).2 ∧
      Opposite (corner (face N P f) a) (corner (face N P f) b)
        (corner (face N P f) (remaining a b)) (corner (face N P g) (remaining c d)) := by
  obtain ⟨u,v,hpu,hpv,hvp,hvu⟩ := hd i hi
  have hkl : k=0 ∨ k=1 ∨ k=2 := by omega
  rw [patchEnds_explicit N i k hi]
  rcases hkl with rfl | rfl | rfl
  · simp only [ite_true,Nat.add_zero,edge_rung]
    rw [face_left N P i hi,face_right N P i hi]
    refine ⟨0,2,1,2,by decide,by decide,?_,?_,?_,?_,?_⟩
    all_goals first | (simp [label,gen_left N i hi,gen_right N i hi,Labels.labelAt]) | skip
    simp [corner,remaining,hpu,hpv,h0,h1]
    unfold Opposite orient
    grind
  · simp only [show ¬(1:Nat)=0 by decide,ite_false,ite_true,edge_left]
    rw [face_left N P i hi]
    by_cases hn : i+1<N
    · rw [show 2*i+2=2*(i+1) by omega,face_left N P (i+1) hn,prev_next]
      obtain ⟨u',v',hpu',hpv',hvp',hvu'⟩ := hd (i+1) hn
      rw [prev_next,hpv] at hpu'
      have huv : u'=v := (congrArg Prod.snd hpu').symm
      subst u'
      refine ⟨1,2,1,0,by decide,by decide,?_,?_,?_,?_,?_⟩
      all_goals first | (simp [label,gen_left N i hi,gen_left N (i+1) hn,prev_next,Labels.labelAt]) | skip
      simp [corner,remaining,hpu,hpv,hpv',h0]
      unfold Opposite orient
      grind
    · rw [show 2*i+2=2*N by omega,face_base N P (by omega)]
      have hl : 284+N=285+i := by omega
      rw [hl]
      refine ⟨1,2,0,2,by decide,by decide,?_,?_,?_,?_,?_⟩
      all_goals first | (simp [label,gen_left N i hi,gen_base N (by omega),hl,Labels.labelAt]) | skip
      simp [corner,remaining,hpu,hpv,h0,h1]
      unfold Opposite orient
      grind
  · simp only [show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,ite_false,edge_right]
    rw [face_right N P i hi]
    by_cases hn : i+1<N
    · rw [ite_eq_left hn,show 2*i+3=2*(i+1)+1 by omega,face_right N P (i+1) hn,prev_next]
      obtain ⟨u',v',hpu',hpv',hvp',hvu'⟩ := hd (i+1) hn
      rw [prev_next,hpv] at hpu'
      have huv : u'=v := (congrArg Prod.snd hpu').symm
      subst u'
      refine ⟨0,2,0,1,by decide,by decide,?_,?_,?_,?_,?_⟩
      all_goals first | (simp [label,gen_right N i hi,gen_right N (i+1) hn,prev_next,Labels.labelAt]) | skip
      simp [corner,remaining,hpu,hpv,hpv',h1]
      unfold Opposite orient
      grind
    · rw [ite_eq_right hn,face_base N P (by omega)]
      have hl : 284+N=285+i := by omega
      rw [hl]
      refine ⟨0,2,1,2,by decide,by decide,?_,?_,?_,?_,?_⟩
      all_goals first | (simp [label,gen_right N i hi,gen_base N (by omega),hl,Labels.labelAt]) | skip
      simp [corner,remaining,hpu,hpv,h0,h1]
      unfold Opposite orient
      grind

#print axioms hinge_labelled
end ConvexUnfolding.SectionJ.Development.SourceFlat
