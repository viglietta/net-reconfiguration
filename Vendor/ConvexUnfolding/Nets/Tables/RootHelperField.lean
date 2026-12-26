module
public import ConvexUnfolding.Nets.Tables.RootFixedStrain
public import ConvexUnfolding.Nets.Tables.RootHelperCurvature
public import ConvexUnfolding.Nets.TheoremT.TableGeometry

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Helper curvature in the actual upper development before D2
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootHelpers
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (F0 extFaces extFaces0)
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface (W srcN)
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.Development (treeVertexField)
noncomputable section

theorem gradient_exchange (P : Nat → Q2) (H : Nat → Rat) (a b c : Nat) :
    gradient P H (a,c,b)=gradient P H (a,b,c) := by
  let u := sub2 (P b) (P a)
  let v := sub2 (P c) (P a)
  let x := H b-H a
  let y := H c-H a
  change ((y*u.2-x*v.2)/det2 v u,(v.1*x-u.1*y)/det2 v u)=
    ((x*v.2-y*u.2)/det2 u v,(u.1*y-v.1*x)/det2 u v)
  have hd : det2 v u = -det2 u v := by simp only [det2]; grind
  rw [hd]
  simp only [Rat.div_def,Field.inv_neg,Prod.mk.injEq]
  constructor <;> grind

set_option maxRecDepth 20000 in
theorem upper_guard_gradient (N j i : Nat) (hj : j<13) (hi : i<templateFaces.length)
    (o : SectionD.BinarySourceAssembly.Output) :
    upperGrad (refP o) (refH o) N (guardOff j+i) = guardGradient N j o (guardOff j+i) := by
  have hn : templateFaces.length=137 := by decide
  have hi' : i<137 := by omega
  have h := congrArg (fun l : List (Nat × Nat × Nat) => l[i]?) (guard_slice j hj)
  simp only [List.getElem?_take_of_lt hi',List.getElem?_drop,List.getElem?_map,
    List.getElem?_eq_getElem hi,Option.map_some] at h
  have he : F0 (guardOff j+i)=guardImg (guardSpec j) (localFace i) := by
    simp only [F0,localFace,List.getD_eq_getElem?_getD,h,List.getElem?_eq_getElem hi,Option.getD_some]
  rw [upperGrad,he]
  simp only [guardGradient,Nat.add_sub_cancel_left]
  unfold guardImg
  cases (guardSpec j).negative <;> simp only [Bool.false_eq_true,Bool.true_eq,ite_false,ite_true]
  · rfl
  · exact gradient_exchange _ _ _ _ _

theorem actual_tree_helper_nonnegative (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W) (o : SectionD.BinarySourceAssembly.Output)
    (href : Con.reference coeffHeight x=some o) (U : Nat → Fin 3 → Q2)
    (hs : UpperStrain (srcN x) (refP o) (refH o)
      (fun q => treeVertexField x mask U (exteriorTreeFace x mask q)))
    (j v : Nat) (hj : j<3) (hv : G4.isHelper (G4.guardOf j) v=true) :
    0≤Hol.kap (refP o) (treeVertexField x mask U)
      (fun a b => Labels.faceInTree x mask (ST.lfR (srcN x) a b)) v (ST.nbAll (srcN x) v) := by
  have j3 : j=0 ∨ j=1 ∨ j=2 := by omega
  have starts := MD.starts
  have hv' := hv
  simp only [G4.isHelper,Bool.and_eq_true,decide_eq_true_eq] at hv'
  have hbounds : 10≤v ∧ v<217 := by
    rcases j3 with rfl|rfl|rfl <;> simp only [starts.1,starts.2.1,starts.2.2] at hv' <;> omega
  let z := 3+(v-(G4.guardOf j).vertexStart)
  have hz0 : 3≤z := by dsimp [z]; omega
  have hz1 : z<71 := by dsimp [z]; omega
  have hzv : guardVertex (guardSpec j) z=v := by
    change guardVertex (G4.guardOf j) (3+(v-(G4.guardOf j).vertexStart))=v
    rw [Nat.add_comm 3]
    simp only [guardVertex,Nat.add_sub_cancel]
    omega
  have hs' := actual_helper_sum_nonneg coeffHeight x src hx o href j z hj hz0 hz1
  rw [hzv] at hs'
  have hnb : ST.nbAll (srcN x) v=DF.nbF v := by
    simp only [ST.nbAll,ite_eq_right (show ¬v<3 by omega),ite_eq_right (show ¬285≤v by omega)]
  rw [hnb]
  have hlf : Hol.kap (refP o) (treeVertexField x mask U)
      (fun a b => Labels.faceInTree x mask (ST.lfR (srcN x) a b)) v (DF.nbF v) =
      Hol.kap (refP o) (treeVertexField x mask U)
      (fun a b => Labels.faceInTree x mask (DF.lfN (srcN x) a b)) v (DF.nbF v) := by
    unfold Hol.kap
    apply Hol.lsum_congr
    intro w _
    dsimp only
    rw [ST.lfR_eq (srcN x) v w (by omega),ST.lfR_eq (srcN x) w v (by omega)]
  rw [hlf,tree_fixed_gram x mask v hbounds.1 hbounds.2 _ _ (actual_footprint _ x src hx o href) U hs]
  have hp := helper_pairs hj hz0 hz1
  rw [hzv] at hp
  rw [gramCycle_perm _ hp] at hs' ⊢
  apply Rat.le_trans hs'
  apply le_of_eq_of_le ?_ Rat.le_refl
  unfold gramCycle
  congr 2
  simp only [List.map_map]
  apply List.map_congr_left
  intro p hp'
  have hids := List.all_eq_true.mp h1StarCycleChecks z (List.mem_range'_1.mpr ⟨hz0,by omega⟩)
  simp only [h1StarCycleCheck,Bool.and_eq_true,decide_eq_true_eq] at hids
  obtain ⟨h0,h1⟩ := mem_cycPairs _ _ hp'
  have eqg (i : Nat) (hi : i∈h1StarIndices.getD z []) :=
    upper_guard_gradient (srcN x) j i (by omega)
      (of_decide_eq_true (List.all_eq_true.mp hids.1.1.1.2 i hi)) o
  by_cases h : j=0
  · subst j
    simp only [Function.comp_def,toGlobalPair,ite_true,eqg p.1 h0,eqg p.2 h1]
  · simp only [Function.comp_def,toGlobalPair,h,ite_false,eqg p.1 h0,eqg p.2 h1]

#print axioms actual_tree_helper_nonnegative
end
end ConvexUnfolding.SectionK.RootHelpers
