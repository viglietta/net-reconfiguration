module
public import ConvexUnfolding.Nets.Unfoldings.SourceFanLabels
public import ConvexUnfolding.Nets.Unfoldings.StrictTriangleAxis

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source-face pairs without a shared vertex label

The only such pairs lie on different sides of the source column and are
separated by at least one intervening level. The lower radial edge of the
higher triangle strictly separates all three corners of the lower triangle.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourcePairs
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionJ.Labels (labelAt)
open ConvexUnfolding.SectionG.SourcePatchLabels

theorem source_column_order (N : Nat) (P : Nat → Point Rat)
    (hs : ∀ i, i<N → ∃ u v : Rat, P (prevLabel i)=(1/2,u) ∧ P (285+i)=(1/2,v) ∧ 0<v ∧ v<u)
    {i j : Nat} (hij : i<j) (hj : j<N) : (P (285+j)).2 < (P (285+i)).2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨u,v,hp,hv,_,hq⟩ := hs (j+1) hj
    rw [prev_next] at hp
    have hs' : (P (285+(j+1))).2<(P (285+j)).2 := by rw [hv,hp]; exact hq
    by_cases h : i=j
    · subst i; exact hs'
    · have hh := ih (by omega) (by omega)
      grind

theorem apart_axes (N : Nat) (P : Nat → Point Rat) (h0 : P 0=(0,0)) (h1 : P 1=(1,0))
    (hs : ∀ i, i<N → ∃ u v : Rat, P (prevLabel i)=(1/2,u) ∧ P (285+i)=(1/2,v) ∧ 0<v ∧ v<u)
    (i j : Nat) (hi : i+1<j) (hj : j<N) :
    StrictAxis (face N P (2*i)) (face N P (2*j+1)) ∧
    StrictAxis (face N P (2*i+1)) (face N P (2*j)) := by
  have hiN : i<N := by omega
  obtain ⟨u,v,hp,hq,hv,huv⟩ := hs i hiN
  obtain ⟨w,z,hr,ht,_,hwz⟩ := hs j hj
  have hp' : prevLabel j=285+(j-1) := by
    have h : j=(j-1)+1 := by omega
    conv => lhs; rw [h,prev_next]
  have bord := source_column_order N P hs (i:=i) (j:=j-1) (by omega) (by omega)
  rw [←hp',hr,hq] at bord
  rw [face_left N P i hiN,face_right N P j hj,face_right N P i hiN,face_left N P j hj,
    h0,h1,hp,hq,hr,ht]
  exact ⟨left_high huv bord hwz hv,right_high huv bord hwz hv⟩

inductive FanFace (N f : Nat) : Prop
  | left (i : Nat) (hi : i<N) (he : f=2*i)
  | right (i : Nat) (hi : i<N) (he : f=2*i+1)
  | base (he : f=2*N)

theorem fan_face (N f : Nat) (hf : f≤2*N) : FanFace N f := by
  by_cases hb : f=2*N
  · exact .base hb
  by_cases he : f%2=0
  · exact .left (f/2) (by omega) (by omega)
  · exact .right (f/2) (by omega) (by omega)

def NoShared (N f g : Nat) : Prop :=
  ∀ i j : Fin 3, label N f i≠label N g j

theorem noShared_symm (N f g : Nat) (h : NoShared N f g) : NoShared N g f :=
  fun i j => Ne.symm (h j i)

theorem opposite_levels (N i j : Nat) (hi : i<N) (hj : j<N)
    (h : NoShared N (2*i) (2*j+1)) : i+1<j ∨ j+1<i := by
  have h0 := h 2 2
  have h1 := h 2 1
  have h2 := h 0 2
  simp only [label,gen_left N i hi,gen_right N j hj,labelAt] at h0 h1 h2
  change 285+i ≠ 285+j at h0
  change 285+i ≠ prevLabel j at h1
  change prevLabel i ≠ 285+j at h2
  by_cases a : j=i+1
  · subst j; rw [prev_next] at h1; exact False.elim (h1 rfl)
  by_cases b : i=j+1
  · subst i; rw [prev_next] at h2; exact False.elim (h2 rfl)
  omega

theorem source_pair_axis (N : Nat) (hN : 0<N) (P : Nat → Point Rat)
    (h0 : P 0=(0,0)) (h1 : P 1=(1,0))
    (hs : ∀ i, i<N → ∃ u v : Rat, P (prevLabel i)=(1/2,u) ∧ P (285+i)=(1/2,v) ∧ 0<v ∧ v<u)
    (f g : Nat) (hf : f≤2*N) (hg : g≤2*N) (hh : NoShared N f g) :
    StrictAxis (face N P f) (face N P g) ∨ StrictAxis (face N P g) (face N P f) := by
  have cross (i j : Nat) (hi : i<N) (hj : j<N) (h : NoShared N (2*i) (2*j+1)) :
      StrictAxis (face N P (2*i)) (face N P (2*j+1)) ∨ StrictAxis (face N P (2*j+1)) (face N P (2*i)) := by
    rcases opposite_levels N i j hi hj h with hij|hji
    · exact Or.inl (apart_axes N P h0 h1 hs i j hij hj).1
    · exact Or.inr (apart_axes N P h0 h1 hs j i hji hi).2
  rcases fan_face N f hf with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨rfl⟩ <;>
    rcases fan_face N g hg with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨rfl⟩
  · exact False.elim (hh 1 1 (by simp only [label,gen_left N i hi,gen_left N j hj,labelAt] <;> rfl))
  · exact cross i j hi hj hh
  · exact False.elim (hh 1 0 (by simp only [label,gen_left N i hi,gen_base N hN,labelAt] <;> rfl))
  · exact (cross j i hj hi (noShared_symm _ _ _ hh)).symm
  · exact False.elim (hh 0 0 (by simp only [label,gen_right N i hi,gen_right N j hj,labelAt] <;> rfl))
  · exact False.elim (hh 0 1 (by simp only [label,gen_right N i hi,gen_base N hN,labelAt] <;> rfl))
  · exact False.elim (hh 0 1 (by simp only [label,gen_left N j hj,gen_base N hN,labelAt] <;> rfl))
  · exact False.elim (hh 1 0 (by simp only [label,gen_right N j hj,gen_base N hN,labelAt] <;> rfl))
  · exact False.elim (hh 0 0 rfl)

#print axioms source_pair_axis
end ConvexUnfolding.SectionK.SourcePairs
