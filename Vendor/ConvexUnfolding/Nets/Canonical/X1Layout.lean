module

public import ConvexUnfolding.Nets.Canonical.X1LayoutData
public import ConvexUnfolding.Nets.Canonical.X1Foot
public import ConvexUnfolding.Nets.Canonical.X1FlatCheck
public import ConvexUnfolding.Nets.Canonical.X1Trees
public import ConvexUnfolding.Nets.Exterior.AsmRelabel

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (a), (e): EXT's layout of `e0` on REF's footprint

Write `footP v = RefSem.footTable (un1 v)` (REF's footprint in the one-source labelling).

Proved here (kernel checks plus proofs; no hypotheses):

* `partsB_ok`: the three-tree facts of `e0` used by `x1Core` (three parts, bridges in distinct parts,
  assembly B = the recorded `bList`) as a Boolean, by kernel evaluation of EXT's union-find at `e0`;
* `lowerParts_e0`: the six lower trees of `e0` are the recorded `lowPrs`; `partRim_fast`, the rims;
* `vertsOf_eq_of`: the `mergeSort`/`eraseDups` vertex list of `reflectPart` from a sortedness and
  membership certificate (the kernel cannot reduce `List.mergeSort`);
* `layoutOf_eqV`: EXT's `layoutOf footP 1 e0` is `layoutV footP`, the same fold with the recorded
  vertex lists;
* **`triOf_e0`**: `triOf footP 1 e0 = triL` — EXT's flat layout triangles of `e0` on REF's
  footprint are exactly the recorded triangles (kernel evaluation of the six rim reflections and of
  all 1797 triangles), so the flat classification `flat_classify` applies to X1 itself;
The assembly of Proposition C from these facts is in `ConvexUnfolding.Nets.Canonical.X1PropC`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind

/-- REF's footprint in the one-source labelling. -/
def footP (v : Nat) : Q2 := Con.RefSem.footTable (un1 v)

/-! ## 1. The three trees of `e0` -/

/-- `PartsE0` as a Boolean, with the certified parts (`allParts_e0`). -/
def partsB : Bool :=
  let bridges := [0,1,2].map (fun c => (I0 (portIdx c)).1)
  let parts := partsFast allV DecodeData.L_all ((List.range 1797).filter (fun q => allV q && lk 64 DecodeData.L_all 0 q==q))
  parts.length==3 && partIdx parts (bridges.getD 0 0)!=partIdx parts (bridges.getD 1 0) &&
    partIdx parts (bridges.getD 0 0)!=partIdx parts (bridges.getD 2 0) &&
    partIdx parts (bridges.getD 1 0)!=partIdx parts (bridges.getD 2 0) &&
    (List.range 1797).all (fun q => (partIdx parts q==partIdx parts (bridges.getD 0 0))==bList.contains q)

/-- The three-tree facts of `e0` as a closed Boolean fact (see `X1PropC.partsE0`). -/
def PartsOK : Prop := partsB=true

/-! ## 2. Lower trees and rims -/

theorem lowerParts_e0 : lowerParts 1 e0=lowPrs.map (·.1) := by
  rw [lowParts_e0]
  decide +kernel

theorem lowerRim_one (a : Nat) (ha : a<6) : lowerRim 1 a=(I0 (extEdgesLit.idxOf (rimEdge a))).2 := by
  unfold lowerRim
  have hidx : rimIdx 1 a=extEdgesLit.idxOf (rimEdge a) := by
    unfold rimIdx extEdges; rw [idxOf_map_inj (shiftPair 1) (fun _ _ h => shiftPair_eq.mp h)]
  have hr : ∀ b, b<6 → extEdgesLit.idxOf (rimEdge b)<2697 ∧ isPortB (rimEdge b)=false := by
    have h := rims_ok
    intro b hb
    have hb' : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
    rcases hb' with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [List.map, List.range, List.range.loop, List.cons.injEq] at h <;>
      refine ⟨by omega, by decide⟩
  obtain ⟨hlt, hnp⟩ := hr a ha
  have hE : E0 (extEdgesLit.idxOf (rimEdge a))=rimEdge a := by
    rw [E0_eq]; rw [getD_lt _ (by have := lengths_ok.1; omega)]; exact List.getElem_idxOf _
  rw [hidx, locEnds_nonport 1 _ hlt (by rw [hE]; exact hnp)]

/-- The rim of a lower part, with fast lookups. -/
def rimFast (part : List Nat) : Nat × Nat :=
  rimEdge (((List.range 6).find? (fun a => part.contains (lk 64 CI (0,0) (extEdgesLit.idxOf (rimEdge a))).2)).getD 0)

theorem partRim_fast (part : List Nat) : partRim 1 part=rimFast part := by
  unfold partRim rimFast
  rw [find?_congr_mem _ _ (List.range 6) (fun a ha => by rw [lowerRim_one a (List.mem_range.mp ha), ← lkI])]

theorem rims_e0 : (lowPrs.map (·.1)).zip ((lowPrs.map (·.1)).map rimFast)=lowPrs.map (fun t => (t.1, t.2.1)) := by
  decide +kernel

/-! ## 3. The vertex lists of `reflectPart` from a certificate -/

theorem eraseDups_sorted : ∀ (n : Nat) (l : List Nat), l.length≤n → l.Pairwise (·≤·) → l.eraseDups.Pairwise (·<·)
  | _, [], _, _ => by simp
  | 0, _::_, h, _ => by simp at h
  | n+1, a::l, hn, hp => by
    rw [List.eraseDups_cons]
    have hpa := List.pairwise_cons.mp hp
    have hf : (l.filter (fun b => !b==a)).Pairwise (·≤·) := hpa.2.filter _
    have ih := eraseDups_sorted n _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hn; omega)) hf
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro b hb
    rw [List.mem_eraseDups, List.mem_filter] at hb
    have h1 := hpa.1 b hb.1
    have h2 : b≠a := by simpa using hb.2
    omega

/-- **The vertex list from a certificate**: a strictly sorted list with the same members. -/
theorem vertsOf_eq_of (orig : List Tri) (part vs : List Nat) (hs : vs.Pairwise (·<·))
    (hm : ∀ x, x∈part.flatMap (fun q => triList (orig.getD q (0,0,0))) ↔ x∈vs) : vertsOf orig part=vs := by
  unfold vertsOf
  apply sorted_eq_of_mem _ _ _ hs
  · intro x; rw [List.mem_eraseDups, List.mem_mergeSort]; exact hm x
  · apply eraseDups_sorted _ _ (Nat.le_refl _)
    have := List.pairwise_mergeSort (le:=fun x y : Nat => decide (x≤y))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (part.flatMap (fun q => triList (orig.getD q (0,0,0))))
    exact this.imp (fun h => by simpa using h)

def sortedLt : List Nat → Bool
  | a::b::l => decide (a<b) && sortedLt (b::l)
  | _ => true

theorem sortedLt_sound : ∀ l : List Nat, sortedLt l=true → l.Pairwise (·<·)
  | [], _ => by simp
  | [_], _ => by simp
  | a::b::l, h => by
    unfold sortedLt at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sortedLt_sound (b::l) h.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hc)

/-- Face `q` of the one-source mesh, with fast lookup. -/
def faceF1 (q : Nat) : Tri := SectionC.HistoryPlan.mapLabels (SectionC.FixedGuardConstruction.sourceShift 1) (lk 64 CF (0,0,0) q)

theorem extFaces1_getD (q : Nat) : (extFaces 1).getD q (0,0,0)=faceF1 q := by
  unfold extFaces faceF1
  rw [lkF]
  unfold F0
  have h0 : ((0,0,0) : Tri)=SectionC.HistoryPlan.mapLabels (SectionC.FixedGuardConstruction.sourceShift 1) (0,0,0) := rfl
  conv => lhs; rw [h0]
  exact getD_map' _ _ _ _

theorem extFaces1_eq : extFaces 1=(List.range 1797).map faceF1 := by
  have hl : (extFaces 1).length=1797 := by unfold extFaces; rw [List.length_map]; exact lengths_ok.2.2.1
  apply List.ext_getElem (by rw [hl, List.length_map, List.length_range])
  intro i h1 h2
  have e1 := extFaces1_getD i
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at e1
  rw [Option.getD_some] at e1
  rw [e1, List.getElem_map, List.getElem_range]

/-- The certificate of one lower part: sorted vertex list with the members of its faces. -/
def vertsCert (t : List Nat × (Nat × Nat) × List Nat) : Bool :=
  let fl := t.1.flatMap (fun q => triList (faceF1 q))
  sortedLt t.2.2 && fl.all (fun x => t.2.2.contains x) && t.2.2.all (fun x => fl.contains x)

/-- The vertex-list certificates of the six lower trees, as a closed Boolean fact. -/
def VertsOK : Prop := lowPrs.all vertsCert=true

theorem vertsCert_sound (t : List Nat × (Nat × Nat) × List Nat) (h : vertsCert t=true) :
    vertsOf (extFaces 1) t.1=t.2.2 := by
  unfold vertsCert at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hs, h1⟩, h2⟩ := h
  have hf : (fun q => triList ((extFaces 1).getD q (0,0,0)))=(fun q => triList (faceF1 q)) :=
    funext (fun q => by rw [extFaces1_getD])
  apply vertsOf_eq_of _ _ _ (sortedLt_sound _ hs)
  rw [hf]
  exact fun x => ⟨h1 x, h2 x⟩

/-! ## 4. EXT's layout of `e0` -/

/-- `reflectPart` with its vertex list given. -/
def reflectPartV (P : Nat → Q2) (nv : Nat) (orig : Nat → Tri) (st : LayoutState)
    (pr : List Nat × (Nat × Nat)) (verts : List Nat) : LayoutState :=
  let part := pr.1
  let a := pr.2.1
  let b := pr.2.2
  let o := P a
  let d := sub2 (P b) o
  let step := fun (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) =>
    if (acc.2.lookup v).isSome then acc
    else (acc.1++[(reflectPt o d (P v), v)], acc.2++[(v, nv+acc.1.length)])
  let res := verts.foldl step (st.1, [(a,a),(b,b)])
  let faces := (List.range st.2.1.length).map (fun q =>
    if part.contains q then mapTri res.2 (orig q) else st.2.1.getD q (0,0,0))
  (res.1, faces, st.2.2++[res.2])

theorem reflectPart_eqV (P : Nat → Q2) (nv : Nat) (orig : List Tri) (st : LayoutState) (pr : List Nat × (Nat × Nat)) :
    reflectPart P nv orig st pr=reflectPartV P nv (fun q => orig.getD q (0,0,0)) st pr (vertsOf orig pr.1) := rfl

/-- EXT's layout fold with the recorded lower parts, rims and vertex lists. -/
def layoutV (P : Nat → Q2) : LayoutState :=
  lowPrs.foldl (fun st t => reflectPartV P (901+1) faceF1 st (t.1, t.2.1) t.2.2) ([], (List.range 1797).map faceF1, [])

theorem layoutOf_eqV (hv : VertsOK) (P : Nat → Q2) : layoutOf P 1 e0=layoutV P := by
  unfold layoutOf layoutV
  simp only []
  rw [lowerParts_e0]
  have hr : (lowPrs.map (·.1)).map (partRim 1)=(lowPrs.map (·.1)).map rimFast :=
    List.map_congr_left (fun q _ => partRim_fast q)
  rw [hr, rims_e0, List.foldl_map]
  have hf : (fun q => (extFaces 1).getD q (0,0,0))=faceF1 := funext extFaces1_getD
  rw [foldl_congr_mem _ (fun st t => reflectPartV P (901+1) faceF1 st (t.1, t.2.1) t.2.2) lowPrs (by
    intro st t ht
    rw [reflectPart_eqV]
    simp only []
    rw [vertsCert_sound t (List.all_eq_true.mp hv t ht), hf])]
  rw [extFaces1_eq]

/-- One triangle of EXT's layout of `e0` on REF's footprint equals the recorded one. -/
def triCheck (q : Nat) : Bool :=
  decide ((triList (lface (layoutV footP) q)).map (lP footP 1 (layoutV footP))=triL q)

/-- EXT's 1797 flat triangles of `e0` on REF's footprint equal the recorded ones, as a closed
Boolean fact. -/
def TriOK : Prop := (List.range 1797).all triCheck=true

theorem reflectPartV_len (P : Nat → Q2) (nv : Nat) (orig : Nat → Tri) (st : LayoutState)
    (pr : List Nat × (Nat × Nat)) (vs : List Nat) : (reflectPartV P nv orig st pr vs).2.1.length=st.2.1.length := by
  unfold reflectPartV; simp only [List.length_map, List.length_range]

theorem faces_len (P : Nat → Q2) : (layoutV P).2.1.length=1797 := by
  unfold layoutV
  apply foldl_inv _ (fun st : LayoutState => st.2.1.length=1797) _ _ _ (by simp)
  intro st t _ h
  rw [reflectPartV_len]; exact h

theorem facesC_flat : shapeOK facesC=true ∧ facesC.flatten.length=1797 := by decide +kernel
theorem pt0 : lk 64 ptsC (0,0) 0=footP 0 := by decide +kernel

theorem triOf_e0 (hv : VertsOK) (ht : TriOK) : triOf footP 1 e0=triL := by
  funext q
  unfold triOf
  rw [layoutOf_eqV hv]
  by_cases hq : q<1797
  · have h := List.all_eq_true.mp ht q (List.mem_range.mpr hq)
    unfold triCheck at h
    exact of_decide_eq_true h
  · have h1 : lface (layoutV footP) q=(0,0,0) := by
      unfold lface; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [faces_len]; omega)]; rfl
    have h2 : lk 64 facesC (0,0,0) q=(0,0,0) := by
      rw [← flatten_getD facesC facesC_flat.1]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [facesC_flat.2]; omega)]; rfl
    unfold triL
    rw [h1, h2]
    simp only [triList_def', List.map_cons, List.map_nil]
    have h0 : lP footP 1 (layoutV footP) 0=footP 0 := by unfold lP lpt; rw [ite_eq_left (by omega)]
    rw [h0, pt0]

end ConvexUnfolding.SectionI.CanB
