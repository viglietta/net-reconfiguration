module
public import ConvexUnfolding.Nets.TheoremT.MixedAxisAlgebra
public import ConvexUnfolding.Nets.TheoremT.SourcePairMargins

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The five source shapes on the actual constructor

For every source index, the literal reference coordinates give the two
bounded column parameters. Each root code names the same original vertex
in the actual source triangle.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.SourcePairs

def Represents (N f : Nat) (P : Nat → Q2) (k : Nat) (u v : Rat) : Prop :=
  ∀ n : Fin 3, corner (face N P f) n=point (site (at3 (shape k) n.val)) u v ∧
    (at3 (shape k) n.val<3 → label N f n=at3 (shape k) n.val)

theorem shape_of_column (N T L : Nat) (P : Nat → Q2)
    (hn : 0<N) (ht : 0<T) (p0 : P 0=(0,0)) (p1 : P 1=(1,0)) (p2 : P 2=(1/2,rootY))
    (ps : ∀ i, i<N → P (285+i)=(1/2,literalSourceY N T L i))
    (f : Nat) (hf : f≤2*N) :
    ∃ k, k<5 ∧ ∃ u v : Rat, (0≤u ∧ u≤1) ∧ (0≤v ∧ v≤1) ∧ Represents N f P k u v := by
  have pfirst : P 285=(1/2,centerY) := by
    simpa only [Nat.add_zero,literalSourceY_eq,sourceY_first] using ps 0 hn
  let t := parameter N T L
  have hb (i : Nat) (hi : i<N) : 0≤t i ∧ t i≤1 := parameter_bounds N T L i ht (by omega) hn
  have hzero : (0:Rat)≤0 ∧ (0:Rat)≤1 := by decide
  have root (u v : Rat) :
      P 0=point (site 0) u v ∧ P 1=point (site 1) u v ∧
      P 2=point (site 2) u v ∧ P 285=point (site 3) u v := by
    obtain ⟨a,b,c,d,_⟩ := site_points u v
    exact ⟨p0.trans a.symm,p1.trans b.symm,p2.trans c.symm,pfirst.trans d.symm⟩
  have pU (i : Nat) (hi : i<N) (v : Rat) :
      P (285+i)=point (site 4) (t i) v := by
    rw [(site_points (t i) v).2.2.2.2.1,ps i hi,parameter_ordinate]
  have pV (i : Nat) (hi : i<N) (u : Rat) :
      P (285+i)=point (site 5) u (t i) := by
    rw [(site_points u (t i)).2.2.2.2.2,ps i hi,parameter_ordinate]
  rcases fan_face N f hf with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨rfl⟩
  · cases i with
    | zero =>
      refine ⟨0,by decide,0,0,hzero,hzero,?_⟩
      intro n
      rw [corner_face,label,gen_left N 0 hi]
      obtain ⟨pa,_,pc,pd⟩ := root 0 0
      rcases fin3_cases n with rfl|rfl|rfl
      · exact ⟨pc,fun _ => rfl⟩
      · exact ⟨pa,fun _ => rfl⟩
      · exact ⟨pd,fun h => False.elim ((by decide : ¬3<3) h)⟩
    | succ j =>
      refine ⟨2,by decide,t j,t (j+1),hb j (by omega),hb _ hi,?_⟩
      intro n
      rw [corner_face,label,gen_left N (j+1) hi,prev_next]
      rcases fin3_cases n with rfl|rfl|rfl
      · exact ⟨pU j (by omega) _,fun h => False.elim ((by decide : ¬4<3) h)⟩
      · exact ⟨(root _ _).1,fun _ => rfl⟩
      · exact ⟨pV _ hi _,fun h => False.elim ((by decide : ¬5<3) h)⟩
  · cases i with
    | zero =>
      refine ⟨1,by decide,0,0,hzero,hzero,?_⟩
      intro n
      rw [corner_face,label,gen_right N 0 hi]
      obtain ⟨_,pb,pc,pd⟩ := root 0 0
      rcases fin3_cases n with rfl|rfl|rfl
      · exact ⟨pb,fun _ => rfl⟩
      · exact ⟨pc,fun _ => rfl⟩
      · exact ⟨pd,fun h => False.elim ((by decide : ¬3<3) h)⟩
    | succ j =>
      refine ⟨3,by decide,t j,t (j+1),hb j (by omega),hb _ hi,?_⟩
      intro n
      rw [corner_face,label,gen_right N (j+1) hi,prev_next]
      rcases fin3_cases n with rfl|rfl|rfl
      · exact ⟨(root _ _).2.1,fun _ => rfl⟩
      · exact ⟨pU j (by omega) _,fun h => False.elim ((by decide : ¬4<3) h)⟩
      · exact ⟨pV _ hi _,fun h => False.elim ((by decide : ¬5<3) h)⟩
  · refine ⟨4,by decide,0,t (N-1),hzero,hb _ (by omega),?_⟩
    intro n
    rw [corner_face,label,gen_base N hn,show 284+N=285+(N-1) by omega]
    rcases fin3_cases n with rfl|rfl|rfl
    · exact ⟨(root _ _).1,fun _ => rfl⟩
    · exact ⟨(root _ _).2.1,fun _ => rfl⟩
    · exact ⟨pV _ (by omega) _,fun h => False.elim ((by decide : ¬5<3) h)⟩

theorem source_shape (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (f : Nat) (hf : f≤2*srcN x) :
    ∃ k, k<5 ∧ ∃ u v : Rat, (0≤u ∧ u≤1) ∧ (0≤v ∧ v≤1) ∧ Represents (srcN x) f (refP o) k u v := by
  let N := srcN x
  let T := srcT x
  let L := compressionBits (coeffHeight x)
  let P := refP o
  obtain ⟨_,_,hN,hT,hn,ht,_⟩ := reference_source_data coeffHeight x src hx o href
  rw [hN] at hn; rw [hT] at ht
  obtain ⟨p0,p1,p2⟩ := reference_roots coeffHeight x src hx o href
  have ps (i : Nat) (hi : i<N) : P (285+i)=(1/2,literalSourceY N T L i) := by
    simpa only [hN,hT] using Fib.SPos.refP_source coeffHeight x src hx o href i (by rw [hN]; exact hi)
  exact shape_of_column N T L P hn ht p0 p1 p2 ps f hf

#print axioms source_shape
end ConvexUnfolding.SectionK.MixedFaces
