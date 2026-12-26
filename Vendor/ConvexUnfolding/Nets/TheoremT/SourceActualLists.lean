module

public import ConvexUnfolding.Nets.TheoremT.SourceKappa
public import ConvexUnfolding.Nets.TheoremT.SourceAggregateLists

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Capped source lists are the actual constructor lists

The port holonomy aggregates and the scanned mass/moment estimates now use
literally identical curvature and sample lists of the same reference output.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Development.SourceFlat
open SourceReferenceGradients

theorem reference_curv_eq (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (V : Nat → Fin 3 → Point Rat)
    (hs : FieldStrain (2*srcN x+1) (face (srcN x) (refP o))
      (fun F k => refH o (label (srcN x) F k)) 0 V) (i : Nat) (hi : i<srcN x) :
    curv (srcN x) (refP o) (sourceU (srcN x) V) (285+i)=
      (referenceCurvatures H x o).getD i 0 := by
  simpa only [curv,lf,nb,show ¬285+i=0 by omega,show ¬285+i=1 by omega,
    show ¬285+i=2 by omega,ite_false] using
    reference_source_kap_scan H x src hx o href V hs (capRest (srcN x))
      (referenceCurvatures H x o) (reference_curvature_scan H x src hx o href) i hi

theorem reference_curvature_list (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (V : Nat → Fin 3 → Point Rat)
    (hs : FieldStrain (2*srcN x+1) (face (srcN x) (refP o))
      (fun F k => refH o (label (srcN x) F k)) 0 V) :
    (sources (srcN x)).map (curv (srcN x) (refP o) (sourceU (srcN x) V))=
      referenceCurvatures H x o := by
  have hl := (reference_curvature_bounds H x src hx o href).1
  apply List.ext_getElem (by simp only [sources,List.length_map,List.length_range,hl])
  intro i hi hj
  have hiN : i<srcN x := by simpa only [sources,List.length_map,List.length_range] using hi
  simp only [sources,List.getElem_map,List.getElem_range]
  rw [reference_curv_eq H x src hx o href V hs i hiN]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  rfl

def referenceSample (H : W → Nat) (x : W) (o : BinarySourceAssembly.Output) (z : Nat) : Sample :=
  (SPos.srcHts H x o).getD (z-285) (0,0)

theorem reference_sample_list (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) :
    (sources (srcN x)).map (referenceSample H x o)=SPos.srcHts H x o := by
  have hl : (SPos.srcHts H x o).length=srcN x := by
    rw [SPos.srcHts,SourceConstructor.sourceHeights_length]
    exact (reference_source_data H x src hx o href).2.2.1
  apply List.ext_getElem (by simp only [sources,List.length_map,List.length_range,hl])
  intro i hi hj
  simp only [sources,List.getElem_map,List.getElem_range,referenceSample]
  rw [show 285+i-285=i by omega,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
  rfl

theorem reference_source_sample (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (z : Nat) (hz : Capped.src (srcN x) z) :
    refP o z=(1/2,(referenceSample H x o z).1) := by
  have hN := (reference_source_data H x src hx o href).2.2.1
  have hi : z-285<Con.nOf o := by unfold Capped.src at hz; unfold Con.nOf; omega
  have hp := SPos.refPoint_source H x src hx o href (z-285) hi
  have he : 285+(z-285)=z := by unfold Capped.src at hz; omega
  rw [he] at hp
  simp only [refP,hp,samplePoint,referenceSample]

theorem ownerMask_eq (N : Nat) (own : List Nat) (hown : own.length=N) (c : Nat) :
    ownerMask N own c=own.map (fun v => decide (v=c)) := by
  apply List.ext_getElem (by simp only [ownerMask,sources,List.length_map,List.length_range,hown])
  intro i hi hj
  have hi' : i<own.length := by simpa only [List.length_map] using hj
  simp only [ownerMask,sources,List.getElem_map,List.getElem_range,MC.ownM,
    show ¬285+i<285 by omega,ite_false,show 285+i-285=i by omega]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
  rfl

theorem choose_all_true (ws : List Nat) : SATWeights.choose ws (List.replicate ws.length true)=ws.sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.length_cons,List.replicate_succ,SATWeights.choose,
      Bool.toNat_true,Nat.one_mul,ih,List.sum_cons]

#print axioms reference_curvature_list
#print axioms reference_source_sample
#print axioms ownerMask_eq
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped
