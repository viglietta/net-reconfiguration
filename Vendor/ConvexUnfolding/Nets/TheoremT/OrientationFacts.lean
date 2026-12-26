module

public import ConvexUnfolding.Nets.TheoremT.ExteriorOrientation
public import ConvexUnfolding.Nets.TheoremT.ExteriorRecordEdges
public import ConvexUnfolding.Nets.Tables.RootMassFaces

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Semantic consequences of the exterior orientation certificate
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData

theorem orientationScan_at : ∀ (es fs : List (Nat × Nat)), orientationScan es fs=true →
    ∀ i, i<es.length → orientationPair (es.getD i (0,0)) (fs.getD i (0,0))=true
  | [],_,_,i,hi => False.elim (Nat.not_lt_zero i hi)
  | _::_,[],h,_,_ => by cases h
  | e::es,f::fs,h,0,_ => by
    simp only [orientationScan,Bool.and_eq_true] at h
    exact h.1
  | e::es,f::fs,h,i+1,hi => by
    simp only [orientationScan,Bool.and_eq_true] at h
    exact orientationScan_at es fs h.2 i (by simp at hi; omega)

theorem fixed_incidence_orientation (z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false) :
    ((Fib.DF.dirIn (F0 (I0 z).1) (E0 z).1 (E0 z).2=true ∧
       Fib.DF.dirIn (F0 (I0 z).2) (E0 z).2 (E0 z).1=true) ∨
     (Fib.DF.dirIn (F0 (I0 z).1) (E0 z).2 (E0 z).1=true ∧
       Fib.DF.dirIn (F0 (I0 z).2) (E0 z).1 (E0 z).2=true)) ∧
    (∀ v, v∈triList (F0 (I0 z).1) → v∈triList (F0 (I0 z).2) → v=(E0 z).1 ∨ v=(E0 z).2) := by
  have h := orientationScan_at extEdgesLit incLit orientation_checked z (by rw [lengths_ok.1]; exact hz)
  rw [← E0_eq, ← I0_eq] at h
  unfold orientationPair at h
  rw [hnp] at h
  simp only [Bool.false_eq_true,ite_false,fixedFace_eq,Bool.and_eq_true,Bool.or_eq_true] at h
  refine ⟨h.1,?_⟩
  intro v hv hu
  have hv' := List.all_eq_true.mp h.2 v hv
  rw [List.contains_iff_mem.mpr hu] at hv'
  simpa only [Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq] using hv'

theorem fixed_face_injective (q : Nat) (hq : q<1797) (a b : Fin 3)
    (h : Labels.labelAt (F0 q) a=Labels.labelAt (F0 q) b) : a=b := by
  have hc := Ext.faceOK_at q hq
  change Ext.faceOK q (F0 q)=true at hc
  have hd : ldet (fpLook (F0 q).1) (fpLook (F0 q).2.1) (fpLook (F0 q).2.2)≠0 := by
    intro hz
    by_cases hup : q<561 <;> simp [Ext.faceOK,hup,hz] at hc
  have h01 : (F0 q).1≠(F0 q).2.1 := by
    intro hh
    apply hd
    rw [hh]
    unfold ldet
    grind
  have h12 : (F0 q).2.1≠(F0 q).2.2 := by
    intro hh
    apply hd
    rw [hh]
    unfold ldet
    grind
  have h02 : (F0 q).1≠(F0 q).2.2 := by
    intro hh
    apply hd
    rw [hh]
    unfold ldet
    grind
  exact three_labels_injective (Labels.labelAt (F0 q)) ⟨h01,h12,h02⟩ a b h

theorem labelAt_shift (N : Nat) (t : Tri) (k : Fin 3) :
    Labels.labelAt (SectionC.HistoryPlan.mapLabels (sh N) t) k=sh N (Labels.labelAt t k) := by
  rcases fin3_cases k with rfl|rfl|rfl <;> rfl

theorem exterior_label_injective (N q : Nat) (hq : q<1797) (a b : Fin 3)
    (h : Labels.labelAt ((extFaces N).getD q (0,0,0)) a=
      Labels.labelAt ((extFaces N).getD q (0,0,0)) b) : a=b := by
  rw [X1H.extFaces_getD N q hq,labelAt_shift,labelAt_shift] at h
  exact fixed_face_injective q hq a b (sh_eq.mp h)

/-- A shared original vertex of an adjacent exterior pair is an endpoint. -/
theorem exterior_common_corner (N z : Nat) (hz : z<2697) (hnp : isPortB (E0 z)=false)
    (a c : Fin 3)
    (h : Labels.labelAt ((extFaces N).getD (I0 z).1 (0,0,0)) a=
      Labels.labelAt ((extFaces N).getD (I0 z).2 (0,0,0)) c) :
    Labels.labelAt ((extFaces N).getD (I0 z).1 (0,0,0)) a=(shiftPair N (E0 z)).1 ∨
    Labels.labelAt ((extFaces N).getD (I0 z).1 (0,0,0)) a=(shiftPair N (E0 z)).2 := by
  obtain ⟨hfg,hg⟩ := exterior_index_bounds z hz hnp
  have hf : (I0 z).1<1797 := by omega
  rw [X1H.extFaces_getD N _ hf,X1H.extFaces_getD N _ hg,labelAt_shift,labelAt_shift] at h
  have he := sh_eq.mp h
  have hc := (fixed_incidence_orientation z hz hnp).2 _
    (labelAt_mem (F0 (I0 z).1) a) (by rw [he]; exact labelAt_mem (F0 (I0 z).2) c)
  rw [X1H.extFaces_getD N _ hf,labelAt_shift]
  rcases hc with hc|hc
  · exact Or.inl (congrArg (sh N) hc)
  · exact Or.inr (congrArg (sh N) hc)

#print axioms fixed_incidence_orientation
#print axioms exterior_common_corner
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
