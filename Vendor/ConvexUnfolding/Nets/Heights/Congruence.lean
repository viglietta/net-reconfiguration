module

public import ConvexUnfolding.Nets.Heights.FirstOrder

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Source-blindness of X's first-order pipeline; Lemma 6.7 from two CON facts

Module `ConvexUnfolding.Nets.Heights.Congruence`, namespace `ConvexUnfolding.SectionI.Ext`.

Track X's flat layout, nominal field and contact classification (`ConvexUnfolding.Nets.Exterior.CrossAssembly`),
and the row compiler built on them (`ConvexUnfolding.Nets.Heights.RowCompiler`), read the reference points `P` and
heights `H` only at labels that are **not sources**: `NotSrc N v := v < 285 ∨ 285 + N ≤ v` (the
`N` source labels are `285, …, 284+N`; every source-free face and exterior edge carries labels
`sourceShift N w`).

Proved (no hypotheses beyond those displayed):

* `layoutOf_congr`: `layoutOf` agrees for points agreeing off the sources;
* `layout_inv`: every layout face corner is a non-source label or an appended index
  `≥ 901+N`; every appended point has a non-source origin; every vertex map has such values;
* `rowValue_congr`, `stateContacts_congr`: the row values and the contacts agree for
  `(P, H)` and `(P', H')` agreeing off the sources;
* **`twoPasses_of_con`**: Lemma 6.7 (`TwoPasses H x`) follows from the two CON facts
  `PointsStable H x` (the final and the preliminary reference points agree off the sources) and
  `HeightsSelected H x` (the final reference heights equal `heightsAt` of the preliminary heights
  at the selected reliefs, off the sources).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionI.ReliefSelection (reliefParameter)

/-! ## 1. Non-source labels -/

/-- `v` is not one of the `N` source labels `285, …, 284+N`. -/
def NotSrc (N v : Nat) : Prop := v<285 ∨ 285+N≤v

/-- A layout index: a non-source label, or an appended (reflected) index `≥ 901+N`. -/
def GoodIdx (N v : Nat) : Prop := NotSrc N v ∨ 901+N≤v

theorem triList_def' (t : Nat × Nat × Nat) : triList t=[t.1, t.2.1, t.2.2] := rfl

theorem notSrc_shift (N w : Nat) : NotSrc N (SectionC.FixedGuardConstruction.sourceShift N w) := by
  delta SectionC.FixedGuardConstruction.sourceShift NotSrc
  split <;> omega

theorem extFaces_notSrc (N q : Nat) : ∀ v, v∈triList ((extFaces N).getD q (0,0,0)) → NotSrc N v := by
  intro v hv
  unfold extFaces at hv
  rw [List.getD_eq_getElem?_getD,List.getElem?_map] at hv
  cases h : extFaces0[q]? with
  | none =>
    rw [h] at hv
    simp only [Option.map_none,Option.getD_none,triList_def',List.mem_cons,List.not_mem_nil,or_false] at hv
    delta NotSrc; omega
  | some t =>
    rw [h] at hv
    simp only [Option.map_some,Option.getD_some,triList_def',List.mem_cons,List.not_mem_nil,or_false] at hv
    delta SectionC.HistoryPlan.mapLabels at hv
    rcases hv with rfl|rfl|rfl <;> exact notSrc_shift _ _

theorem partRim_small (N : Nat) (part : List Nat) : (partRim N part).1<285 ∧ (partRim N part).2<285 := by
  unfold partRim rimEdge edgeOf
  cases h : (List.range 6).find? (fun a => part.contains (lowerRim N a)) with
  | none => simp only [Option.getD_none]; omega
  | some a =>
    have := List.mem_range.mp (List.mem_of_find?_eq_some h)
    simp only [Option.getD_some]
    have : (a+1)%6<6 := Nat.mod_lt _ (by omega)
    constructor <;> omega

/-! ## 2. Generic list lemmas -/


theorem foldl_congr_mem {α β : Type} (f g : α → β → α) (l : List β) (h : ∀ a b, b∈l → f a b=g a b) :
    ∀ a, l.foldl f a=l.foldl g a := by
  induction l with
  | nil => intro a; rfl
  | cons b l ih =>
    intro a
    simp only [List.foldl_cons]
    rw [h a b (by simp),ih (fun a' b' hb' => h a' b' (by simp [hb']))]

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] (k : α) :
    ∀ (l : List (α × β)) (b : β), l.lookup k=some b → (k,b)∈l
  | [], b, h => by simp at h
  | (k',b')::l, b, h => by
    by_cases hk : k=k'
    · subst hk; simp at h; subst h; simp
    · have : (k==k')=false := by simp [hk]
      rw [List.lookup_cons,this] at h
      simp only [] at h
      exact List.mem_cons_of_mem _ (lookup_mem k l b h)

theorem lookup_getD_good {P : Nat → Prop} (mp : List (Nat × Nat)) (v : Nat) (hv : P v)
    (hmp : ∀ ab, ab∈mp → P ab.2) : P ((mp.lookup v).getD v) := by
  cases h : mp.lookup v with
  | none => simpa using hv
  | some b => simpa using hmp _ (lookup_mem v mp b h)

/-! ## 3. The layout -/

/-- The vertices visited by `reflectPart` are non-source labels. -/
theorem reflect_verts_notSrc (N : Nat) (part : List Nat) :
    ∀ v, v∈((part.flatMap (fun q => triList ((extFaces N).getD q (0,0,0)))).mergeSort
      (fun x y => decide (x≤y))).eraseDups → NotSrc N v := by
  intro v hv
  have h1 := (List.mem_eraseDups).mp hv
  have h2 := (List.mem_mergeSort).mp h1
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp h2
  exact extFaces_notSrc N q v hq

theorem reflectPart_congr (P P' : Nat → Q2) (N nv : Nat) (st : LayoutState) (pr : List Nat × (Nat × Nat))
    (hP : ∀ v, NotSrc N v → P v=P' v) (ha : NotSrc N pr.2.1) (hb : NotSrc N pr.2.2) :
    reflectPart P nv (extFaces N) st pr=reflectPart P' nv (extFaces N) st pr := by
  unfold reflectPart
  simp only [hP _ ha,hP _ hb]
  rw [foldl_congr_mem
    (fun (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) =>
      if (acc.2.lookup v).isSome then acc
      else (acc.1++[(reflectPt (P' pr.2.1) (sub2 (P' pr.2.2) (P' pr.2.1)) (P v), v)], acc.2++[(v, nv+acc.1.length)]))
    (fun (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) =>
      if (acc.2.lookup v).isSome then acc
      else (acc.1++[(reflectPt (P' pr.2.1) (sub2 (P' pr.2.2) (P' pr.2.1)) (P' v), v)], acc.2++[(v, nv+acc.1.length)]))
    _ (fun acc v hv => by rw [hP v (reflect_verts_notSrc N pr.1 v hv)])]

theorem layoutOf_congr (P P' : Nat → Q2) (N : Nat) (e : List Bool) (hP : ∀ v, NotSrc N v → P v=P' v) :
    layoutOf P N e=layoutOf P' N e := by
  unfold layoutOf
  simp only []
  apply foldl_congr_mem
  intro st pr hpr
  have h2 : pr.2∈(lowerParts N e).map (partRim N) := (List.of_mem_zip hpr).2
  obtain ⟨q,_,hq⟩ := List.mem_map.mp h2
  have hs := partRim_small N q
  have e2 : pr.2=partRim N q := hq.symm
  exact reflectPart_congr P P' N _ st pr hP (by rw [e2]; left; exact hs.1) (by rw [e2]; left; exact hs.2)

/-! ## 4. Layout invariant: corners, origins, vertex maps -/

/-- Invariant of the layout state. -/
def LInv (N : Nat) (st : LayoutState) : Prop :=
  (∀ pv, pv∈st.1 → NotSrc N pv.2) ∧ (∀ f, f∈st.2.1 → ∀ v, v∈triList f → GoodIdx N v) ∧
    (∀ mp, mp∈st.2.2 → ∀ ab, ab∈mp → GoodIdx N ab.2)

theorem extFaces_mem_notSrc (N : Nat) (f : Nat × Nat × Nat) (hf : f∈extFaces N) :
    ∀ v, v∈triList f → NotSrc N v := by
  intro v hv
  unfold extFaces at hf
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
  delta SectionC.HistoryPlan.mapLabels at hv
  simp only [triList_def',List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl <;> exact notSrc_shift _ _

theorem getD_tri_good (N : Nat) (l : List (Nat × Nat × Nat)) (hl : ∀ f, f∈l → ∀ v, v∈triList f → GoodIdx N v)
    (q : Nat) : ∀ v, v∈triList (l.getD q (0,0,0)) → GoodIdx N v := by
  intro v hv
  rw [List.getD_eq_getElem?_getD] at hv
  cases h : l[q]? with
  | none =>
    rw [h] at hv
    simp only [Option.getD_none,triList_def',List.mem_cons,List.not_mem_nil,or_false] at hv
    left; delta NotSrc; omega
  | some f => rw [h] at hv; exact hl f (List.mem_of_getElem? h) v hv

theorem linv_init (N : Nat) : LInv N ([], extFaces N, []) := by
  refine ⟨by simp,?_,by simp⟩
  intro f hf v hv; left; exact extFaces_mem_notSrc N f hf v hv

theorem reflect_fold_inv (N nv : Nat) (hnv : 901+N≤nv) (o d : Q2) (P : Nat → Q2) (vs : List Nat)
    (hvs : ∀ v, v∈vs → NotSrc N v) :
    ∀ acc : List (Q2 × Nat) × List (Nat × Nat), (∀ pv, pv∈acc.1 → NotSrc N pv.2) →
      (∀ ab, ab∈acc.2 → GoodIdx N ab.2) →
      let res := vs.foldl (fun (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) =>
        if (acc.2.lookup v).isSome then acc
        else (acc.1++[(reflectPt o d (P v), v)], acc.2++[(v, nv+acc.1.length)])) acc
      (∀ pv, pv∈res.1 → NotSrc N pv.2) ∧ (∀ ab, ab∈res.2 → GoodIdx N ab.2) := by
  induction vs with
  | nil => intro acc h1 h2; exact ⟨h1,h2⟩
  | cons v vs ih =>
    intro acc h1 h2
    simp only [List.foldl_cons]
    apply ih (fun w hw => hvs w (by simp [hw]))
    · split
      · exact h1
      · intro pv hpv
        simp only [List.mem_append,List.mem_singleton] at hpv
        rcases hpv with h|rfl
        · exact h1 pv h
        · exact hvs v (by simp)
    · split
      · exact h2
      · intro ab hab
        simp only [List.mem_append,List.mem_singleton] at hab
        rcases hab with h|rfl
        · exact h2 ab h
        · right; simp only; omega

theorem reflectPart_inv (P : Nat → Q2) (N nv : Nat) (hnv : 901+N≤nv) (st : LayoutState)
    (pr : List Nat × (Nat × Nat)) (ha : NotSrc N pr.2.1) (hb : NotSrc N pr.2.2) (hst : LInv N st) :
    LInv N (reflectPart P nv (extFaces N) st pr) := by
  obtain ⟨h1,h2,h3⟩ := hst
  have hf := reflect_fold_inv N nv hnv (P pr.2.1) (sub2 (P pr.2.2) (P pr.2.1)) P _
    (reflect_verts_notSrc N pr.1) (st.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)]) h1 (by
      intro ab hab
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hab
      rcases hab with rfl|rfl
      · left; exact ha
      · left; exact hb)
  unfold reflectPart
  simp only []
  refine ⟨hf.1,?_,?_⟩
  · intro f hfm v hv
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hfm
    split at hv
    · unfold mapTri at hv
      simp only [triList_def',List.mem_cons,List.not_mem_nil,or_false] at hv
      have hc := fun w (hw : w∈triList ((extFaces N).getD q (0,0,0))) =>
        lookup_getD_good (P:=GoodIdx N) _ w (Or.inl (extFaces_notSrc N q w hw)) hf.2
      rcases hv with rfl|rfl|rfl
      · exact hc _ (by simp [triList_def'])
      · exact hc _ (by simp [triList_def'])
      · exact hc _ (by simp [triList_def'])
    · exact getD_tri_good N st.2.1 h2 q v hv
  · intro mp hmp ab hab
    simp only [List.mem_append,List.mem_singleton] at hmp
    rcases hmp with h|rfl
    · exact h3 mp h ab hab
    · exact hf.2 ab hab

theorem foldl_inv {α β : Type} (f : α → β → α) (I : α → Prop) (l : List β)
    (h : ∀ a b, b∈l → I a → I (f a b)) : ∀ a, I a → I (l.foldl f a) := by
  induction l with
  | nil => intro a ha; exact ha
  | cons b l ih =>
    intro a ha
    simp only [List.foldl_cons]
    exact ih (fun a' b' hb' => h a' b' (by simp [hb'])) _ (h a b (by simp) ha)

theorem layout_inv (P : Nat → Q2) (N : Nat) (e : List Bool) : LInv N (layoutOf P N e) := by
  unfold layoutOf
  simp only []
  apply foldl_inv _ _ _ _ _ (linv_init N)
  intro st pr hpr hst
  have h2 : pr.2∈(lowerParts N e).map (partRim N) := (List.of_mem_zip hpr).2
  obtain ⟨q,_,hq⟩ := List.mem_map.mp h2
  have hs := partRim_small N q
  have e2 : pr.2=partRim N q := hq.symm
  exact reflectPart_inv P N _ (Nat.le_refl _) st pr (by rw [e2]; left; exact hs.1)
    (by rw [e2]; left; exact hs.2) hst

/-! ## 5. Consequences of the invariant -/

theorem lface_good (P : Nat → Q2) (N : Nat) (e : List Bool) (q : Nat) :
    ∀ v, v∈triList (lface (layoutOf P N e) q) → GoodIdx N v :=
  getD_tri_good N _ (layout_inv P N e).2.1 q

theorem lpt_congr (P P' : Nat → Q2) (N : Nat) (L : LayoutState) (hP : ∀ v, NotSrc N v → P v=P' v)
    (i : Nat) (hi : GoodIdx N i) : lpt P N L i=lpt P' N L i := by
  unfold lpt
  split
  · rcases hi with h|h
    · exact hP i h
    · omega
  · rfl

theorem lorig_notSrc (N : Nat) (L : LayoutState) (hL : LInv N L) (i : Nat) (hi : GoodIdx N i) :
    NotSrc N (lorig N L i) := by
  unfold lorig
  split
  · rcases hi with h|h
    · exact h
    · omega
  · rw [List.getD_eq_getElem?_getD]
    cases h : L.1[i-(901+N)]? with
    | none => simp only [Option.getD_none]; delta NotSrc; omega
    | some pv => simp only [Option.getD_some]; exact hL.1 pv (List.mem_of_getElem? h)

theorem selectedHinges_good (N : Nat) (e : List Bool) (L : LayoutState) (hL : LInv N L) :
    ∀ h, h∈selectedHinges N e L → GoodIdx N h.2.2.1 ∧ GoodIdx N h.2.2.2 := by
  intro h hh
  unfold selectedHinges at hh
  simp only [] at hh
  have h1 := (List.mem_mergeSort).mp hh
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h1
  have hlab : NotSrc N (shiftPair N (E0 x)).1 ∧ NotSrc N (shiftPair N (E0 x)).2 :=
    ⟨notSrc_shift _ _,notSrc_shift _ _⟩
  split
  · generalize hmp : L.2.2.getD (partIdx (lowerParts N e) (I0 x).1) [] = mp
    have hmpg : ∀ ab, ab∈mp → GoodIdx N ab.2 := by
      intro ab hab
      rw [← hmp,List.getD_eq_getElem?_getD] at hab
      cases hq : L.2.2[partIdx (lowerParts N e) (I0 x).1]? with
      | none => rw [hq] at hab; simp at hab
      | some m => rw [hq] at hab; exact hL.2.2 m (List.mem_of_getElem? hq) ab hab
    have ha := lookup_getD_good (P:=GoodIdx N) mp _ (Or.inl hlab.1) hmpg
    have hb := lookup_getD_good (P:=GoodIdx N) mp _ (Or.inl hlab.2) hmpg
    simp only []
    constructor
    · rcases Nat.le_total ((mp.lookup (shiftPair N (E0 x)).1).getD (shiftPair N (E0 x)).1)
        ((mp.lookup (shiftPair N (E0 x)).2).getD (shiftPair N (E0 x)).2) with hle|hle
      · rw [Nat.min_eq_left hle]; exact ha
      · rw [Nat.min_eq_right hle]; exact hb
    · rcases Nat.le_total ((mp.lookup (shiftPair N (E0 x)).1).getD (shiftPair N (E0 x)).1)
        ((mp.lookup (shiftPair N (E0 x)).2).getD (shiftPair N (E0 x)).2) with hle|hle
      · rw [Nat.max_eq_right hle]; exact hb
      · rw [Nat.max_eq_left hle]; exact ha
  · exact ⟨Or.inl hlab.1,Or.inl hlab.2⟩

/-! ## 6. The nominal field reads only non-source labels -/

section Field
variable (P P' : Nat → Q2) (H H' : Nat → Rat) (N : Nat) (e : List Bool)
  (hP : ∀ v, NotSrc N v → P v=P' v) (hH : ∀ v, NotSrc N v → H v=H' v)

include hP in
theorem lP_congr (i : Nat) (hi : GoodIdx N i) : lP P N (layoutOf P N e) i=lP P' N (layoutOf P N e) i :=
  lpt_congr P P' N _ hP i hi

include hH in
theorem lH_congr (i : Nat) (hi : GoodIdx N i) : lH H N (layoutOf P N e) i=lH H' N (layoutOf P N e) i := by
  unfold lH
  exact hH _ (lorig_notSrc N _ (layout_inv P N e) i hi)

include hP hH in
theorem capG_congr (q : Nat) : capG P H N (layoutOf P N e) q=capG P' H' N (layoutOf P N e) q := by
  have hc := lface_good P N e q
  unfold capG gradient
  generalize hf : lface (layoutOf P N e) q = f at hc
  have h1 : GoodIdx N f.1 := hc _ (by simp [triList_def'])
  have h2 : GoodIdx N f.2.1 := hc _ (by simp [triList_def'])
  have h3 : GoodIdx N f.2.2 := hc _ (by simp [triList_def'])
  simp only []
  rw [lP_congr P P' N e hP _ h1,lP_congr P P' N e hP _ h2,lP_congr P P' N e hP _ h3,
    lH_congr P H H' N e hH _ h1,lH_congr P H H' N e hH _ h2,lH_congr P H H' N e hH _ h3]

include hP hH in
theorem capS_congr : capS P H N (layoutOf P N e)=capS P' H' N (layoutOf P N e) := by
  funext q p
  unfold capS
  rw [capG_congr P P' H H' N e hP hH q]

include hP hH in
theorem fieldAt_congr : fieldAt P H N (layoutOf P N e)=fieldAt P' H' N (layoutOf P N e) := by
  funext q fld p
  unfold fieldAt
  rw [capS_congr P P' H H' N e hP hH]

/-- The step of X's `propStep` with its ingredients as parameters. -/
def stepWith (uf : Q2 → Q2) (cs : Nat → Q2 → Q2) (lp : Nat → Q2)
    (acc : List (Option (Rat × Q2)) × List Nat) (gab : Nat × Nat × Nat) :
    List (Option (Rat × Q2)) × List Nat :=
  if (acc.1.getD gab.1 none).isSome then acc else
  let pa := lp gab.2.1
  let pb := lp gab.2.2
  let ed := sub2 pb pa
  let want := sub2 (sub2 (uf pb) (uf pa)) (cs gab.1 ed)
  let om2 := dot2 want (J2 ed)/dot2 ed ed
  let tr2 := sub2 (sub2 (uf pa) (cs gab.1 pa)) (scale2 om2 (J2 pa))
  (acc.1.set gab.1 (some (om2, tr2)), gab.1::acc.2)

theorem adjOf_good (sel : List (Nat × Nat × (Nat × Nat))) (hs : ∀ h, h∈sel → GoodIdx N h.2.2.1 ∧ GoodIdx N h.2.2.2)
    (f : Nat) : ∀ gab, gab∈adjOf sel f → GoodIdx N gab.2.1 ∧ GoodIdx N gab.2.2 := by
  intro gab hg
  unfold adjOf at hg
  obtain ⟨h,hh,hfm⟩ := List.mem_filterMap.mp hg
  have := hs h hh
  split at hfm
  · cases hfm; exact this
  · split at hfm
    · cases hfm; exact this
    · cases hfm

include hP hH in
theorem propStep_congr (sel : List (Nat × Nat × (Nat × Nat)))
    (hs : ∀ h, h∈sel → GoodIdx N h.2.2.1 ∧ GoodIdx N h.2.2.2) (st : List (Option (Rat × Q2)) × List Nat) :
    propStep P H N (layoutOf P N e) sel st=propStep P' H' N (layoutOf P N e) sel st := by
  unfold propStep
  split
  · rfl
  · rename_i f rest _
    show List.foldl (stepWith (fieldAt P H N (layoutOf P N e) f ((st.1.getD f none).getD (0,(0,0))))
        (capS P H N (layoutOf P N e)) (lP P N (layoutOf P N e))) (st.1, rest) (adjOf sel f)=
      List.foldl (stepWith (fieldAt P' H' N (layoutOf P N e) f ((st.1.getD f none).getD (0,(0,0))))
        (capS P' H' N (layoutOf P N e)) (lP P' N (layoutOf P N e))) (st.1, rest) (adjOf sel f)
    rw [fieldAt_congr P P' H H' N e hP hH,capS_congr P P' H H' N e hP hH]
    apply foldl_congr_mem
    intro acc gab hg
    have hgood := adjOf_good N sel hs f gab hg
    unfold stepWith
    rw [lP_congr P P' N e hP _ hgood.1,lP_congr P P' N e hP _ hgood.2]

include hP hH in
theorem propagate_congr (sel : List (Nat × Nat × (Nat × Nat)))
    (hs : ∀ h, h∈sel → GoodIdx N h.2.2.1 ∧ GoodIdx N h.2.2.2) (root : Nat) :
    propagate P H N (layoutOf P N e) sel root=propagate P' H' N (layoutOf P N e) sel root := by
  unfold propagate
  have : propStep P H N (layoutOf P N e) sel=propStep P' H' N (layoutOf P N e) sel :=
    funext (propStep_congr P P' H H' N e hP hH sel hs)
  rw [this]

theorem sourcePhases_congr (Q Q' : Nat → Q2) (h0 : Q 0=Q' 0) (h1 : Q 1=Q' 1) (h2 : Q 2=Q' 2)
    (a b c d f g : Rat) : sourcePhases Q a b c d f g=sourcePhases Q' a b c d f g := by
  unfold sourcePhases bary
  rw [h0,h1,h2]

end Field

/-! ## 7. Nominal values, row values, contacts -/

/-- `nominalValue` with its ingredients as parameters. -/
def nvWith (lp : Nat → Q2) (prop : Nat → List (Option (Rat × Q2))) (ph : List (Rat × Q2))
    (cs : Nat → Q2 → Q2) (fa : Nat → Rat × Q2 → Q2 → Q2) (L : LayoutState) (q k : Nat) : Q2 :=
  let bridges := [0,1,2].map (fun c => (I0 (portIdx c)).1)
  let comps := [0,1,2].map (fun i => prop (bridges.getD i 0))
  let field := fun (q : Nat) => ([0,1,2].find? (fun i => ((comps.getD i []).getD q none).isSome)).map (fun i =>
    let fl := (((comps.getD i []).getD q none).getD (0,(0,0)))
    let phi := ph.getD i (0,(0,0))
    let root := bridges.getD i 0
    let off := sub2 phi.2 (cs root (lp i))
    (fl.1+phi.1, add2 fl.2 off))
  fa q ((field q).getD (0,(0,0))) (lp ((triList (lface L q)).getD k 0))

theorem nominalValue_eq (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool)
    (q k : Nat) : nominalValue P H nu O N e q k=
      nvWith (lP P N (layoutOf P N e)) (propagate P H N (layoutOf P N e) (selectedHinges N e (layoutOf P N e)))
        (sourcePhases (lP P N (layoutOf P N e)) nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2))
        (capS P H N (layoutOf P N e)) (fieldAt P H N (layoutOf P N e)) (layoutOf P N e) q k := rfl

theorem nvWith_congr (lp lp' : Nat → Q2) (prop : Nat → List (Option (Rat × Q2))) (ph : List (Rat × Q2))
    (cs : Nat → Q2 → Q2) (fa : Nat → Rat × Q2 → Q2 → Q2) (L : LayoutState) (q k : Nat)
    (h012 : ∀ i, i<3 → lp i=lp' i)
    (hc : lp ((triList (lface L q)).getD k 0)=lp' ((triList (lface L q)).getD k 0)) :
    nvWith lp prop ph cs fa L q k=nvWith lp' prop ph cs fa L q k := by
  unfold nvWith
  simp only []
  rw [hc]
  congr 2
  generalize hfind : List.find? _ [0,1,2] = r
  cases r with
  | none => rfl
  | some i =>
    have hi : i∈[0,1,2] := List.mem_of_find?_eq_some hfind
    have hi3 : i<3 := by simp at hi; omega
    simp only [Option.map_some]
    rw [h012 i hi3]

section Row
variable (P P' : Nat → Q2) (H H' : Nat → Rat) (N : Nat) (e : List Bool)
  (hP : ∀ v, NotSrc N v → P v=P' v) (hH : ∀ v, NotSrc N v → H v=H' v)

theorem small_good (i : Nat) (hi : i<3) : GoodIdx N i := by left; delta NotSrc; omega

theorem corner_good (q k : Nat) : GoodIdx N ((triList (lface (layoutOf P N e) q)).getD k 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (triList (lface (layoutOf P N e) q))[k]? with
  | none => exact small_good N 0 (by omega)
  | some v => exact lface_good P N e q v (List.mem_of_getElem? h)

include hP hH in
theorem nominalValue_congr (nu : Rat) (O : Q2) (q k : Nat) :
    nominalValue P H nu O N e q k=nominalValue P' H' nu O N e q k := by
  rw [nominalValue_eq,nominalValue_eq P' H',← layoutOf_congr P P' N e hP]
  have hsel := selectedHinges_good N e _ (layout_inv P N e)
  have hprop : propagate P H N (layoutOf P N e) (selectedHinges N e (layoutOf P N e))=
      propagate P' H' N (layoutOf P N e) (selectedHinges N e (layoutOf P N e)) :=
    funext (propagate_congr P P' H H' N e hP hH _ hsel)
  rw [hprop,capS_congr P P' H H' N e hP hH,fieldAt_congr P P' H H' N e hP hH,
    sourcePhases_congr _ (lP P' N (layoutOf P N e)) (lP_congr P P' N e hP 0 (small_good N 0 (by omega)))
      (lP_congr P P' N e hP 1 (small_good N 1 (by omega))) (lP_congr P P' N e hP 2 (small_good N 2 (by omega)))]
  apply nvWith_congr
  · intro i hi; exact lP_congr P P' N e hP i (small_good N i hi)
  · exact lP_congr P P' N e hP _ (corner_good P N e q k)

include hP hH in
theorem rowValue_congr (nu : Rat) (O : Q2) (f g : Nat) (r : Row) :
    rowValue P H nu O N e f g r=rowValue P' H' nu O N e f g r := by
  unfold rowValue
  rw [nominalValue_congr P P' H H' N e hP hH,nominalValue_congr P P' H H' N e hP hH]

include hP in
theorem stateContacts_congr : stateContacts P N e=stateContacts P' N e := by
  unfold stateContacts
  simp only []
  rw [← layoutOf_congr P P' N e hP]
  have ht : ∀ q, (triList (lface (layoutOf P N e) q)).map (lP P N (layoutOf P N e))=
      (triList (lface (layoutOf P N e) q)).map (lP P' N (layoutOf P N e)) := by
    intro q
    apply List.map_congr_left
    intro v hv
    exact lP_congr P P' N e hP v (lface_good P N e q v hv)
  simp only [ht]

end Row

/-! ## 8. Lemma 6.7 from two CON facts -/

/-- **CON fact 1**: the final reference `Con.reference H x` and the preliminary reference have the
same points at every non-source label. -/
def PointsStable (H : W → Nat) (x : W) : Prop :=
  ∀ o o', Con.preliminary x=some o → Con.reference H x=some o' →
    ∀ v, NotSrc (srcN x) v → refP o' v=refP o v

/-- **CON fact 2**: at every non-source label the final reference height is the preliminary
height with the 136 birth heights recomputed at the selected reliefs (Python `heights_at`). -/
def HeightsSelected (H : W → Nat) (x : W) : Prop :=
  ∀ o o', Con.preliminary x=some o → Con.reference H x=some o' →
    ∀ v, NotSrc (srcN x) v →
      refH o' v=heightsAt (refH o) (Con.relief (srcN x) (srcT x) (reliefParameter (H x))) v

/-- **Lemma 6.7 from the two CON facts.** -/
theorem twoPasses_of_con (H : W → Nat) (x : W) (h1 : PointsStable H x) (h2 : HeightsSelected H x) :
    TwoPasses H x := by
  intro o o' ho ho' e _ _
  have hP := h1 o o' ho ho'
  have hH := h2 o o' ho ho'
  refine ⟨stateContacts_congr _ _ _ e hP,?_⟩
  intro f g r _
  exact rowValue_congr _ _ _ _ _ e hP hH nuC circumC f g r

end ConvexUnfolding.SectionI.Ext
