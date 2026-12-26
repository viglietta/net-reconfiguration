module
public import ConvexUnfolding.Nets.Labels.StarRoots
public import ConvexUnfolding.Nets.Heights.Nondegenerate
public import ConvexUnfolding.Nets.Body.Spec

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Face and vertex bounds on each descendant star

A lower face can meet the upper disk only at rim vertices 3 through 8.
The remaining lower labels are shifted above all source vertices. A
corrected star face at a source, root or helper is therefore an upper or
source face. All its three vertices lie in the constructor's point list.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootMass
open ConvexUnfolding.SectionG.SourcePatchLabels (Corner gen)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionC.HistoryPlan (mapLabels)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)
open ConvexUnfolding.SectionI.Interface (W srcN)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

def lowerPoint (v : Nat) : Bool := decide ((3≤v ∧ v<9) ∨ 285≤v)

def lowerFaceCheck (f : Nat × Nat × Nat) : Bool := lowerPoint f.1 && lowerPoint f.2.1 && lowerPoint f.2.2

set_option maxRecDepth 10000 in
theorem lower_face_checks : (extFaces0.drop 561).all lowerFaceCheck=true := by decide +kernel

private theorem suffix_member {α : Type} (l : List α) (d : α) (k q : Nat) (h0 : k≤q) (h1 : q<l.length) :
    l.getD q d∈l.drop k := by
  have hi : q-k < (l.drop k).length := by simp only [List.length_drop]; omega
  have hm := List.getElem_mem (l:=l.drop k) (n:=q-k) hi
  simp only [List.getElem_drop,show k+(q-k)=q by omega] at hm
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h1,Option.getD_some] using hm

theorem lower_face_labels (q : Nat) (hl : 561≤q) (hq : q<1797) : lowerFaceCheck (F0 q)=true := by
  apply List.all_eq_true.mp lower_face_checks
  apply suffix_member extFaces0 (0,0,0) 561 q hl
  rw [lengths_ok.2.2.1]
  exact hq

private theorem shifted_not_dom (N v : Nat) (hh : lowerPoint v=true) : ¬ST.Dom N (sh N v) := by
  unfold lowerPoint at hh
  have hv := _root_.of_decide_eq_true hh
  unfold ST.Dom sh sourceShift
  split <;> omega

private theorem lower_no_dom (N q z : Nat) (hl : 561≤q) (hq : q<1797) (hz : ST.Dom N z) :
    ¬Corner z (mapLabels (sh N) (F0 q)) := by
  have h := lower_face_labels q hl hq
  simp only [lowerFaceCheck,Bool.and_eq_true] at h
  intro hh
  change z=sh N (F0 q).1 ∨ z=sh N (F0 q).2.1 ∨ z=sh N (F0 q).2.2 at hh
  rcases hh with rfl|rfl|rfl
  · exact shifted_not_dom _ _ h.1.1 hz
  · exact shifted_not_dom _ _ h.1.2 hz
  · exact shifted_not_dom _ _ h.2 hz

private theorem edge_corners {z w : Nat} {f : Nat × Nat × Nat} (hne : z≠w)
    (he : hasEdge f (min z w,max z w)=true) : Corner z f ∧ Corner w f := by
  by_cases h : z≤w
  · rw [Nat.min_eq_left h,Nat.max_eq_right h] at he
    exact (CanB.hasEdge_iff_corners _ _ (show z<w by omega)).mp he
  · rw [Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)] at he
    exact ((CanB.hasEdge_iff_corners _ _ (show w<z by omega)).mp he).symm

private theorem dom_face_bound {N z q : Nat} (hz : ST.Dom N z) (hq : q<Ext.nFaces N)
    (hc : Corner z (CanB.FF N q)) : q<2*N+1+561 := by
  unfold Ext.nFaces at hq
  by_cases h : q<2*N+1+561
  · exact h
  · rw [CanB.FF_ext _ _ (by omega) hq] at hc
    exact False.elim (lower_no_dom N (q-(2*N+1)) z (by omega) (by omega) hz hc)

theorem incident_upper_bound (N z w q : Nat) (hn : 1≤N) (hz : ST.Dom N z)
    (hw : w∈ST.nbAll N z) (hq : q=ST.lfR N z w ∨ q=ST.lfR N w z) : q<2*N+1+561 := by
  have hs := ConvexUnfolding.SectionJ.Labels.star_pair_all N z hn hz w hw
  rcases hq with rfl|rfl
  · exact dom_face_bound hz hs.1 (edge_corners hs.distinct hs.2.2.2.1).1
  · exact dom_face_bound hz hs.2.1 (edge_corners hs.distinct hs.2.2.2.2).1

theorem full_corner_bound (N q w : Nat) (hq : q<Ext.nFaces N) (h : Corner w (CanB.FF N q)) : w<901+N := by
  by_cases hs : q≤2*N
  · rw [CanB.FF_src _ _ hs] at h
    unfold gen Corner at h
    repeat' split at h
    all_goals dsimp only at h; omega
  · unfold Ext.nFaces at hq
    rw [CanB.FF_ext _ _ (by omega) hq] at h
    let g := q-(2*N+1)
    have hg := Ext.faceOK_at g (by dsimp [g]; omega)
    change Ext.faceOK g (F0 g)=true at hg
    simp only [Ext.faceOK,Bool.and_eq_true,decide_eq_true_eq] at hg
    have shift_bound (v : Nat) (hv : v<901) : sh N v<901+N := by
      unfold sh sourceShift; split <;> omega
    change w=sh N (F0 g).1 ∨ w=sh N (F0 g).2.1 ∨ w=sh N (F0 g).2.2 at h
    rcases h with rfl|rfl|rfl
    · exact shift_bound _ hg.1.1.1
    · exact shift_bound _ hg.1.1.2
    · exact shift_bound _ hg.1.2

theorem star_neighbor_bound (N z w : Nat) (hn : 1≤N) (hz : ST.Dom N z) (hw : w∈ST.nbAll N z) : w<901+N := by
  have hs := ConvexUnfolding.SectionJ.Labels.star_pair_all N z hn hz w hw
  exact full_corner_bound _ _ _ hs.1 (edge_corners hs.distinct hs.2.2.2.1).2

theorem star_neighbor_count (N z : Nat) (hn : 1≤N) (hz : ST.Dom N z) :
    (ST.nbAll N z).length≤901+N := by
  have sub : ST.nbAll N z ⊆ List.range (901+N) := fun w hw =>
    List.mem_range.mpr (star_neighbor_bound N z w hn hz hw)
  simpa only [List.length_range] using (ST.disk_cyc N z hn hz).1.length_le_of_subset sub

theorem full_corner_vertexCount (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : Output) (ho : Con.reference H x=some o) (q w : Nat) (hq : q<Ext.nFaces (srcN x))
    (hw : Corner w (CanB.FF (srcN x) q)) : w<Con.vertexCount o := by
  have hn := (Con.source_link x src hx _ _ o ho).2.2.1
  change w<901+o.compiled.weights.length
  rw [hn]
  exact full_corner_bound _ _ _ hq hw

#print axioms incident_upper_bound
#print axioms full_corner_vertexCount
#print axioms star_neighbor_bound
end ConvexUnfolding.SectionK.RootMass
