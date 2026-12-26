import Bridge.ChainBaseline
import ConvexUnfolding.Nets.Tables.RootHelperField

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding
open SectionC.FixedGuardData (guardVertex)
open SectionH.CountingExterior.ExteriorMesh (F0 extFaces extFaces0)
open SectionI SectionI.Ext SectionI.Fib SectionI.H1Cert
open SectionI.HGT (qsum)
open SectionJ SectionJ.Registered SectionJ.TheoremT
open SectionK.RootHelpers
open SingleCut
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

def localVertex (j : Nat) := guardVertex (guardSpec j)

theorem local_gradient (P : Nat → Q2) (H : Nat → Rat) (j i : Nat) (hj : j < 13)
    (hi : i < templateFaces.length) :
    upperGrad P H 0 (guardOff j+i) =
      gradient (P ∘ localVertex j) (H ∘ localVertex j) (localFace i) := by
  have hn : templateFaces.length = 137 := by decide
  have hi' : i < 137 := by omega
  have h := congrArg (fun l : List (Nat × Nat × Nat) => l[i]?) (guard_slice j hj)
  simp only [List.getElem?_take_of_lt hi',List.getElem?_drop,List.getElem?_map,
    List.getElem?_eq_getElem hi,Option.map_some] at h
  have he : F0 (guardOff j+i) = guardImg (guardSpec j) (localFace i) := by
    simp only [F0,localFace,List.getD_eq_getElem?_getD,h,List.getElem?_eq_getElem hi,Option.getD_some]
  simp only [upper_gradient,he]
  unfold guardImg
  cases (guardSpec j).negative <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · rfl
  · exact gradient_exchange _ _ _ _ _

theorem signed_helper (P : Nat → Q2) (H : Nat → Rat)
    {j z : Nat} (hj : j < 3) (hl : 3 ≤ z) (hu : z < 71) :
    let K := starCurv (P ∘ localVertex j) (h1Star z) (H ∘ localVertex j)
    gramCycle (upperGrad P H 0) (fixedPairs (localVertex j z)) =
      if j=0 then K else -K := by
  intro K
  rw [localVertex,gramCycle_perm _ (helper_pairs hj hl hu)]
  let g := fun i => gradient (P ∘ localVertex j) (H ∘ localVertex j) (localFace i)
  let pairs := cycPairs (h1StarIndices.getD z [])
  have hK : K=gramCycle g pairs := by
    simp only [K,starCurv,curvB,h1Star,cycPairs_map,List.map_map,gramCycle,pairs,g,localFace,Function.comp_def]
  rw [hK]
  let G := fun i => g (i-guardOff j)
  have eq : gramCycle (upperGrad P H 0) (pairs.map (toGlobalPair j)) =
      gramCycle G (pairs.map (toGlobalPair j)) := by
    unfold gramCycle
    congr 2
    simp only [List.map_map]
    apply List.map_congr_left
    intro p hp
    have hids := List.all_eq_true.mp h1StarCycleChecks z (List.mem_range'_1.mpr ⟨hl,by omega⟩)
    simp only [h1StarCycleCheck,Bool.and_eq_true,decide_eq_true_eq] at hids
    obtain ⟨h0,h1⟩ := mem_cycPairs _ _ hp
    have eqg (i : Nat) (hi : i ∈ h1StarIndices.getD z []) :
        upperGrad P H 0 (guardOff j+i) = G (guardOff j+i) := by
      rw [local_gradient P H j i (by omega) (of_decide_eq_true (List.all_eq_true.mp hids.1.1.1.2 i hi))]
      simp only [G,g,Nat.add_sub_cancel_left]
    by_cases h : j=0
    · subst j
      simp only [Function.comp_def,toGlobalPair,ite_true,eqg p.1 h0,eqg p.2 h1]
    · simp only [Function.comp_def,toGlobalPair,h,ite_false,eqg p.1 h0,eqg p.2 h1]
  rw [eq]
  have hgrad (i : Nat) : G (guardOff j+i)=g i := by simp only [G,Nat.add_sub_cancel_left]
  by_cases h : j=0
  · subst j
    simp only [gramCycle,List.map_map,Function.comp_def,toGlobalPair,ite_true,hgrad,pairs]
  · simp only [gramCycle,List.map_map,Function.comp_def,toGlobalPair,h,ite_false,hgrad,pairs]
    let D := fun p : Nat × Nat => det2 (g p.1) (g p.2)
    let ps := cycPairs (h1StarIndices.getD z [])
    have he : ps.map (fun p => det2 (g p.2) (g p.1))=ps.map (fun p => (-1:Rat)*D p) := by
      apply List.map_congr_left
      intro p _
      simp only [D,det2]; grind
    change qsum (ps.map (fun p => det2 (g p.2) (g p.1)))/2 = -(qsum (ps.map D)/2)
    rw [he,qsum_map_smul]
    grind

end
end Bridge.Chain.Cuts.FanPath
