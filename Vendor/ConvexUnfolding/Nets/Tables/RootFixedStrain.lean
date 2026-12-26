module
public import ConvexUnfolding.Nets.Unfoldings.SourceTreeField
public import ConvexUnfolding.Nets.Tables.RootHelperPairs
public import ConvexUnfolding.Nets.TheoremT.ReferenceFaces
public import ConvexUnfolding.Nets.Tables.RootStarGram
public import ConvexUnfolding.Nets.Tables.RootHelperCurvature
public import ConvexUnfolding.Nets.Tables.RootMassFaces

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual field curvature at an upper fixed vertex

Face numbers in the fixed star are local to the exterior table. Relabelling
them by the global tree visits leaves each edge rotation unchanged.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootHelpers
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (F0)
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface (W srcN)
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.Hol (kap lsum)
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.Development (treeVertexField)
noncomputable section

def upperLabel (N q : Nat) (i : Fin 3) : Nat :=
  sourceShift N (HGT.corner (F0 q) i.val)

def upperTriangle (P : Nat → Q2) (N q : Nat) : Triangle Rat :=
  ⟨P (upperLabel N q 0),P (upperLabel N q 1),P (upperLabel N q 2)⟩

theorem corner_upper (P : Nat → Q2) (N q : Nat) (k : Fin 3) :
    corner (upperTriangle P N q) k=P (upperLabel N q k) := by
  rcases SectionI.Fib.CP.fin3 k with rfl|rfl|rfl <;> rfl

def upperGrad (P : Nat → Q2) (H : Nat → Rat) (N q : Nat) : Q2 :=
  gradient (P ∘ sourceShift N) (H ∘ sourceShift N) (F0 q)

theorem upper_nondegenerate (N : Nat) (P : Nat → Q2) (hP : FootprintAt P N)
    (q : Nat) (hq : q<561) : Nondegenerate (upperTriangle P N q) := by
  let f := F0 q
  have hok := faceOK_at q (show q<1797 by omega)
  change faceOK q f = true at hok
  simp only [faceOK,Bool.and_eq_true,hq,ite_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h0,h1⟩,h2⟩,hs⟩ := hok
  change det2 (sub2 (P (sourceShift N f.2.1)) (P (sourceShift N f.1)))
    (sub2 (P (sourceShift N f.2.2)) (P (sourceShift N f.1)))≠0
  rw [hP _ h0,hP _ h1,hP _ h2]
  exact Rat.ne_of_gt (fpPt_det_pos _ _ _ h0 h1 h2 hs)

theorem upper_gradient_dot (N : Nat) (P : Nat → Q2) (H : Nat → Rat) (q : Nat)
    (hnd : Nondegenerate (upperTriangle P N q)) (a b : Fin 3) :
    dot (upperGrad P H N q) (sub (P (upperLabel N q b)) (P (upperLabel N q a)))=
      H (upperLabel N q b)-H (upperLabel N q a) :=
  HGT.gradient_dot_corners (P ∘ sourceShift N) (H ∘ sourceShift N) (F0 q) hnd a.val b.val a.isLt b.isLt

def UpperStrain (N : Nat) (P : Nat → Q2) (H : Nat → Rat) (u : Nat → Nat → Q2) : Prop :=
  ∀ q, q<561 → ∀ a b : Fin 3,
    2*dot (sub (P (upperLabel N q b)) (P (upperLabel N q a)))
      (sub (u q (upperLabel N q b)) (u q (upperLabel N q a))) =
      (H (upperLabel N q b)-H (upperLabel N q a))*(H (upperLabel N q b)-H (upperLabel N q a))

theorem upper_directed_corners {q a b : Nat} (h : DF.dirIn (F0 q) a b=true) :
    ∃ i j : Fin 3, i≠j ∧ HGT.corner (F0 q) i.val=a ∧ HGT.corner (F0 q) j.val=b := by
  unfold DF.dirIn at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with (⟨h0,h1⟩ | ⟨h0,h1⟩) | ⟨h0,h1⟩
  · exact ⟨0,1,by decide,h0,h1⟩
  · exact ⟨1,2,by decide,h0,h1⟩
  · exact ⟨2,0,by decide,h0,h1⟩

theorem fixed_incident_corners (N z : Nat) (hz0 : 10≤z) (hz1 : z<217)
    (w : Nat) (hw : w∈DF.nbF z) (q : Nat) (hq : q=DF.lfE z w ∨ q=DF.lfE w z) :
    q<561 ∧ ∃ i j : Fin 3, i≠j ∧ upperLabel N q i=z ∧ upperLabel N q j=w := by
  obtain ⟨_,_,hlt,_,hf⟩ := DF.fixed_disk z hz0 hz1
  obtain ⟨hl,hf,hr,hg,_⟩ := hf w hw
  have hz' := sourceShift_small N z (show z<285 by omega)
  have hw' := sourceShift_small N w (hlt w hw)
  rcases hq with rfl|rfl
  · obtain ⟨i,j,hij,hi,hj⟩ := upper_directed_corners hf
    exact ⟨hl,i,j,hij,by rw [upperLabel,hi,hz'],by rw [upperLabel,hj,hw']⟩
  · obtain ⟨j,i,hji,hj,hi⟩ := upper_directed_corners hg
    exact ⟨hr,i,j,Ne.symm hji,by rw [upperLabel,hi,hz'],by rw [upperLabel,hj,hw']⟩

theorem lsum_half (l : List Nat) (f : Nat → Rat) :
    lsum l (fun w => f w/2) = HGT.qsum (l.map f)/2 := by
  induction l with
  | nil => change (0:Rat)=0/2; decide +kernel
  | cons a l ih => rw [SectionI.Fib.Hol.lsum_cons,List.map_cons,qsum_cons',ih]; grind

theorem fixed_gram (N z : Nat) (hz0 : 10≤z) (hz1 : z<217) (P : Nat → Q2)
    (H : Nat → Rat) (hP : FootprintAt P N) (u : Nat → Nat → Q2) (hs : UpperStrain N P H u) :
    kap P u DF.lfE z (DF.nbF z)=gramCycle (upperGrad P H N) (fixedPairs z) := by
  have hg := labelled_star_gram P H u DF.lfE z (DF.nbF z) (DF.fixed_disk z hz0 hz1).2.1
    561 (upperLabel N) (upperTriangle P N) (upperGrad P H N) (corner_upper P N)
    (upper_nondegenerate N P hP)
    (fun w hw q hq => fixed_incident_corners N z hz0 hz1 w hw q hq) hs
    (fun q hq => upper_gradient_dot N P H q (upper_nondegenerate N P hP q hq))
  rw [hg,lsum_half]
  simp only [gramCycle,fixedPairs,List.map_map,Function.comp_def,det,det2]

theorem tree_fixed_gram (x mask : W) (z : Nat) (hz0 : 10≤z) (hz1 : z<217)
    (P : Nat → Q2) (H : Nat → Rat) (hP : FootprintAt P (srcN x)) (U : Nat → Fin 3 → Q2)
    (hs : UpperStrain (srcN x) P H (fun q => treeVertexField x mask U (exteriorTreeFace x mask q))) :
    kap P (treeVertexField x mask U) (fun a b => Labels.faceInTree x mask (DF.lfN (srcN x) a b))
      z (DF.nbF z)=gramCycle (upperGrad P H (srcN x)) (fixedPairs z) := by
  rw [←fixed_gram (srcN x) z hz0 hz1 P H hP _ hs]
  unfold kap
  apply SectionI.Fib.Hol.lsum_congr
  intro w hw
  have hw' := (DF.fixed_disk z hz0 hz1).2.2.1 w hw
  simp only [DF.lfN,DF.lfP_fixed _ _ z w (by omega) hw' (Or.inl (by omega)),
    DF.lfP_fixed _ _ w z hw' (by omega) (Or.inr (by omega)),exteriorTreeFace,SectionI.Fib.Hol.rotOf]
  rw [Nat.add_comm (DF.lfE z w),Nat.add_comm (DF.lfE w z)]

#print axioms tree_fixed_gram
end
end ConvexUnfolding.SectionK.RootHelpers
