module

public import ConvexUnfolding.Nets.Heights.Congruence

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, item (a): X1 does not depend on the number of sources

Write `relab N v = v` for `v < 285` and `v + N - 1` otherwise: it maps the labels of the mesh with
one source to those of the mesh with `N` sources (`relab N (sourceShift 1 w) = sourceShift N w`).

Proved here (no hypotheses beyond those displayed):

* `layoutOf_relab`: the layout for `N` sources is the layout for one source with every vertex label
  and every appended index relabelled by `relab N` (points read through `P1 v = P (relab N v)`,
  `v < 902`);
* `selectedHinges_relab`, `propagate_relab`, `capS_relab`, `fieldAt_relab`;
* `x1Of_eq_core` (`rfl`): `x1Of` split into the flat triangles `triOf`, the field `fieldOf`, the
  values `valueOf`, the hinge test `hingeOf` and the remaining combinatorial conjuncts `x1Core`;
* **`x1Of_relabel`**: `x1Of P Hh nu O N e = x1Of P1 H1 nu O 1 e` for `N ≥ 1` whenever
  `P1 v = P (relab N v)` and `H1 v = Hh (relab N v)` for all `v < 902`;
* `x1Of_congr`: `x1Of` reads `P`, `Hh` only off the sources (from HGT's lemmas);
* **`x1Of_to_one`**: the same as `x1Of_relabel` with the source label `285` excluded;
* **`x1_eq_local`**: for every valid word `x` with `Con.reference Hc x = some o`, if the fixed
  vertices carry an input-independent footprint `P0` and heights `H0` in the `0`-source labelling
  (`(refPoint o (sourceShift N w)).(x,y) = P0 w`, `.z = H0 w` for `w < 901`; this is W's /
  W3's statement, taken here as a hypothesis), then
  `x1 Hc x e = x1Of (P0 ∘ un1) (H0 ∘ un1) nuC circumC 1 e` for every mask `e`.

So Proposition C reduces to one instance of `x1Of` with one source, whose only input dependence is
through the heights `H0`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind

/-! ## 1. The relabelling -/

/-- One-source labels to `N`-source labels. -/
def relab (N v : Nat) : Nat := if v<285 then v else v+N-1

theorem relab_lt (N : Nat) (hN : 1≤N) (a b : Nat) : relab N a<relab N b ↔ a<b := by
  unfold relab; split <;> split <;> omega

theorem relab_le (N : Nat) (hN : 1≤N) (a b : Nat) : relab N a≤relab N b ↔ a≤b := by
  unfold relab; split <;> split <;> omega

theorem relab_inj (N : Nat) (hN : 1≤N) (a b : Nat) (h : relab N a=relab N b) : a=b := by
  unfold relab at h; split at h <;> split at h <;> omega

theorem relab_small (N v : Nat) (h : v<285) : relab N v=v := by
  unfold relab; rw [ite_eq_left h]

theorem relab_shift (N : Nat) (hN : 1≤N) (w : Nat) :
    relab N (SectionC.FixedGuardConstruction.sourceShift 1 w)=SectionC.FixedGuardConstruction.sourceShift N w := by
  unfold relab; delta SectionC.FixedGuardConstruction.sourceShift
  by_cases h : w<285
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega : ¬ (w+1<285))]; omega

theorem relab_big (N : Nat) (i : Nat) (hi : 902≤i) : relab N i=i+N-1 := by
  unfold relab; rw [ite_eq_right (by omega)]

theorem relab_lt_iff (N : Nat) (hN : 1≤N) (i : Nat) : relab N i<901+N ↔ i<901+1 := by
  unfold relab; split <;> omega

theorem relab_min (N : Nat) (hN : 1≤N) (a b : Nat) : min (relab N a) (relab N b)=relab N (min a b) := by
  rcases Nat.le_total a b with h|h
  · rw [Nat.min_eq_left h, Nat.min_eq_left ((relab_le N hN a b).mpr h)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right ((relab_le N hN b a).mpr h)]

theorem relab_max (N : Nat) (hN : 1≤N) (a b : Nat) : max (relab N a) (relab N b)=relab N (max a b) := by
  rcases Nat.le_total a b with h|h
  · rw [Nat.max_eq_right h, Nat.max_eq_right ((relab_le N hN a b).mpr h)]
  · rw [Nat.max_eq_left h, Nat.max_eq_left ((relab_le N hN b a).mpr h)]

/-- Relabel a triangle, a pair, an appended point's origin, a hinge. -/
def tmap (f : Nat → Nat) (t : Tri) : Tri := (f t.1, f t.2.1, f t.2.2)
def pmap (f : Nat → Nat) (p : Nat × Nat) : Nat × Nat := (f p.1, f p.2)
def omap (f : Nat → Nat) (po : Q2 × Nat) : Q2 × Nat := (po.1, f po.2)
def hmap (f : Nat → Nat) (h : Nat × Nat × (Nat × Nat)) : Nat × Nat × (Nat × Nat) := (h.1, h.2.1, pmap f h.2.2)

theorem triList_tmap (f : Nat → Nat) (t : Tri) : triList (tmap f t)=(triList t).map f := rfl

/-- Relabel a layout state. -/
def mapL (N : Nat) (L : LayoutState) : LayoutState :=
  (L.1.map (omap (relab N)), L.2.1.map (tmap (relab N)), L.2.2.map (List.map (pmap (relab N))))

/-- The appended points of a one-source layout state have fixed origins `< 902`. -/
def OrigOK (L : LayoutState) : Prop := ∀ po, po∈L.1 → po.2<901+1

/-! ## 2. Generic list lemmas -/

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (n : Nat) (d : α) :
    (l.map f).getD n (f d)=f (l.getD n d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map]

theorem getD_tmap (N : Nat) (l : List Tri) (q : Nat) :
    (l.map (tmap (relab N))).getD q (0,0,0)=tmap (relab N) (l.getD q (0,0,0)) := by
  have h0 : ((0,0,0) : Tri)=tmap (relab N) (0,0,0) := by simp only [tmap, relab_small N 0 (by omega)]
  conv => lhs; rw [h0]
  exact getD_map' _ _ _ _

theorem getD_omap (N : Nat) (l : List (Q2 × Nat)) (k : Nat) :
    (l.map (omap (relab N))).getD k ((0,0),0)=omap (relab N) (l.getD k ((0,0),0)) := by
  have h0 : (((0,0),0) : Q2 × Nat)=omap (relab N) ((0,0),0) := by simp only [omap, relab_small N 0 (by omega)]
  conv => lhs; rw [h0]
  exact getD_map' _ _ _ _

theorem eraseDups_map_inj (f : Nat → Nat) (hf : ∀ a b, f a=f b → a=b) :
    ∀ (n : Nat) (l : List Nat), l.length≤n → (l.map f).eraseDups=l.eraseDups.map f
  | _, [], _ => rfl
  | 0, _::_, h => by simp at h
  | n+1, a::l, h => by
    rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons, List.filter_map]
    have hp : ((fun b => !b == f a) ∘ f)=(fun b => !b == a) := by
      funext b
      simp only [Function.comp]
      by_cases hb : b=a
      · subst hb; simp
      · have : f b≠f a := fun he => hb (hf _ _ he)
        have e1 : (f b==f a)=false := beq_eq_false_iff_ne.mpr this
        have e2 : (b==a)=false := beq_eq_false_iff_ne.mpr hb
        rw [e1, e2]
    rw [hp, eraseDups_map_inj f hf n _ (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))]

theorem lookup_map_inj (f : Nat → Nat) (hf : ∀ a b, f a=f b → a=b) (k : Nat) :
    ∀ (l : List (Nat × Nat)), (l.map (pmap f)).lookup (f k)=(l.lookup k).map f
  | [] => rfl
  | (a,b)::l => by
    rw [List.map_cons]
    show (((f a, f b))::(l.map (pmap f))).lookup (f k)=(((a,b)::l).lookup k).map f
    rw [List.lookup_cons, List.lookup_cons]
    by_cases h : k=a
    · subst h; simp
    · have : f k≠f a := fun he => h (hf _ _ he)
      have e1 : (f k==f a)=false := by simp [this]
      have e2 : (k==a)=false := by simp [h]
      rw [e1, e2]
      exact lookup_map_inj f hf k l

theorem find?_congr_mem {α : Type} (p q : α → Bool) : ∀ (l : List α), (∀ a, a∈l → p a=q a) →
    l.find? p=l.find? q
  | [], _ => rfl
  | a::l, h => by
    rw [List.find?_cons, List.find?_cons, h a (by simp),
      find?_congr_mem p q l (fun b hb => h b (by simp [hb]))]

theorem foldl_sim {α β : Type} (f g : α → β → α) (m : α → α) (I : α → Prop) :
    ∀ (l : List β) (a : α), I a → (∀ b a', b∈l → I a' → f (m a') b=m (g a' b) ∧ I (g a' b)) →
      l.foldl f (m a)=m (l.foldl g a) ∧ I (l.foldl g a)
  | [], _, ha, _ => ⟨rfl, ha⟩
  | b::l, a, ha, h => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := h b a (by simp) ha
    rw [h1]
    exact foldl_sim f g m I l _ h2 (fun b' a' hb' ha' => h b' a' (by simp [hb']) ha')

/-! ## 3. Faces, parts and rims for `N` and for one source -/

theorem extFaces_relab (N : Nat) (hN : 1≤N) : extFaces N=(extFaces 1).map (tmap (relab N)) := by
  unfold extFaces
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  show (SectionC.FixedGuardConstruction.sourceShift N t.1, SectionC.FixedGuardConstruction.sourceShift N t.2.1,
      SectionC.FixedGuardConstruction.sourceShift N t.2.2)=
    (relab N (SectionC.FixedGuardConstruction.sourceShift 1 t.1), relab N (SectionC.FixedGuardConstruction.sourceShift 1 t.2.1),
      relab N (SectionC.FixedGuardConstruction.sourceShift 1 t.2.2))
  rw [relab_shift N hN, relab_shift N hN, relab_shift N hN]

theorem extFaces0_lt : extFaces0.all (fun t => decide (t.1<901) && decide (t.2.1<901) && decide (t.2.2<901))=true := by
  decide +kernel

theorem extFaces1_lt (q : Nat) : ∀ v, v∈triList ((extFaces 1).getD q (0,0,0)) → v<901+1 := by
  intro v hv
  unfold extFaces at hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hv
  cases h : extFaces0[q]? with
  | none =>
    rw [h] at hv
    simp only [Option.map_none, Option.getD_none, triList_def', List.mem_cons, List.not_mem_nil, or_false] at hv
    omega
  | some t =>
    rw [h] at hv
    simp only [Option.map_some, Option.getD_some] at hv
    have ht := List.all_eq_true.mp extFaces0_lt t (List.mem_of_getElem? h)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    delta SectionC.HistoryPlan.mapLabels at hv
    simp only [triList_def', List.mem_cons, List.not_mem_nil, or_false] at hv
    delta SectionH.CountingExterior.ExteriorMesh.sh SectionC.FixedGuardConstruction.sourceShift at hv
    rcases hv with rfl|rfl|rfl <;> split <;> omega

theorem lowerParts_eq (N : Nat) (e : List Bool) : lowerParts N e=lowerParts 1 e := by
  unfold lowerParts; rw [selEdges_eq N e lowerV]

theorem partRim_eq (N : Nat) (part : List Nat) : partRim N part=partRim 1 part := by
  unfold partRim
  rw [find?_congr_mem _ _ (List.range 6) (fun a ha => by rw [lowerRim_eq N a (List.mem_range.mp ha)])]

/-! ## 4. The layout -/

section Layout
variable (N : Nat) (hN : 1≤N) (P P1 : Nat → Q2) (hP : ∀ v, v<901+1 → P1 v=P (relab N v))

include hN hP in
theorem fold_relab (o d : Q2) (vs : List Nat) (hvs : ∀ v, v∈vs → v<901+1) :
    ∀ acc : List (Q2 × Nat) × List (Nat × Nat), (∀ po, po∈acc.1 → po.2<901+1) →
      let fN := fun (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) =>
        if (acc.2.lookup v).isSome then acc
        else (acc.1++[(reflectPt o d (P v), v)], acc.2++[(v, (901+N)+acc.1.length)])
      let f1 := fun (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) =>
        if (acc.2.lookup v).isSome then acc
        else (acc.1++[(reflectPt o d (P1 v), v)], acc.2++[(v, (901+1)+acc.1.length)])
      (vs.map (relab N)).foldl fN (acc.1.map (omap (relab N)), acc.2.map (pmap (relab N)))=
        ((vs.foldl f1 acc).1.map (omap (relab N)), (vs.foldl f1 acc).2.map (pmap (relab N))) ∧
      (∀ po, po∈(vs.foldl f1 acc).1 → po.2<901+1) := by
  intro acc hacc
  simp only []
  rw [List.foldl_map]
  have key := foldl_sim
    (fun (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) =>
        if (acc.2.lookup (relab N v)).isSome then acc
        else (acc.1++[(reflectPt o d (P (relab N v)), relab N v)], acc.2++[(relab N v, (901+N)+acc.1.length)]))
    (fun (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) =>
        if (acc.2.lookup v).isSome then acc
        else (acc.1++[(reflectPt o d (P1 v), v)], acc.2++[(v, (901+1)+acc.1.length)]))
    (fun acc => (acc.1.map (omap (relab N)), acc.2.map (pmap (relab N))))
    (fun acc => ∀ po, po∈acc.1 → po.2<901+1) vs acc hacc (by
      intro v a hv ha
      have hinj := relab_inj N hN
      simp only []
      rw [lookup_map_inj (relab N) hinj v a.2, Option.isSome_map]
      by_cases hs : (a.2.lookup v).isSome=true
      · rw [ite_eq_left hs, ite_eq_left hs]; exact ⟨rfl, ha⟩
      · have hs' : (a.2.lookup v).isSome=false := Bool.eq_false_iff.mpr hs
        rw [ite_eq_right (by rw [hs']; simp), ite_eq_right (by rw [hs']; simp)]
        refine ⟨?_, ?_⟩
        · rw [List.map_append, List.map_append, List.length_map, hP v (hvs v hv)]
          simp only [List.map_cons, List.map_nil, omap, pmap]
          rw [relab_big N (901+1+a.1.length) (by omega), show 901+1+a.1.length+N-1=901+N+a.1.length by omega]
        · intro po hpo
          simp only [List.mem_append, List.mem_singleton] at hpo
          rcases hpo with h|rfl
          · exact ha po h
          · exact hvs v hv)
  exact key

/-- The vertex list visited by `reflectPart`. -/
def vertsOf (orig : List Tri) (part : List Nat) : List Nat :=
  ((part.flatMap (fun q => triList (orig.getD q (0,0,0)))).mergeSort (fun x y => decide (x≤y))).eraseDups

include hN in
theorem vertsOf_relab (part : List Nat) :
    vertsOf ((extFaces 1).map (tmap (relab N))) part=(vertsOf (extFaces 1) part).map (relab N) := by
  unfold vertsOf
  have hfl : part.flatMap (fun q => triList (((extFaces 1).map (tmap (relab N))).getD q (0,0,0)))=
      (part.flatMap (fun q => triList ((extFaces 1).getD q (0,0,0)))).map (relab N) := by
    rw [List.map_flatMap]
    congr 1
    funext q
    rw [getD_tmap, triList_tmap]
  rw [hfl, ← List.map_mergeSort (r:=fun x y => decide (x≤y)) (fun a _ b _ => by
      simp only [decide_eq_decide]; exact (relab_le N hN a b).symm)]
  exact eraseDups_map_inj (relab N) (relab_inj N hN) _ _ (Nat.le_refl _)

theorem vertsOf_lt (part : List Nat) : ∀ v, v∈vertsOf (extFaces 1) part → v<901+1 := by
  intro v hv
  unfold vertsOf at hv
  have h1 := (List.mem_eraseDups).mp hv
  have h2 := (List.mem_mergeSort).mp h1
  obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp h2
  exact extFaces1_lt q v hq

include hN in
theorem mapTri_relab (mp : List (Nat × Nat)) (t : Tri) :
    mapTri (mp.map (pmap (relab N))) (tmap (relab N) t)=tmap (relab N) (mapTri mp t) := by
  unfold mapTri tmap
  simp only []
  rw [lookup_map_inj (relab N) (relab_inj N hN), lookup_map_inj (relab N) (relab_inj N hN),
    lookup_map_inj (relab N) (relab_inj N hN), Option.getD_map, Option.getD_map, Option.getD_map]

include hN hP in
theorem reflectPart_relab (L : LayoutState) (hL : OrigOK L) (pr : List Nat × (Nat × Nat))
    (ha : pr.2.1<285) (hb : pr.2.2<285) :
    reflectPart P (901+N) ((extFaces 1).map (tmap (relab N))) (mapL N L) pr=
      mapL N (reflectPart P1 (901+1) (extFaces 1) L pr) ∧ OrigOK (reflectPart P1 (901+1) (extFaces 1) L pr) := by
  have hPa : P pr.2.1=P1 pr.2.1 := by rw [hP _ (by omega), relab_small N _ ha]
  have hPb : P pr.2.2=P1 pr.2.2 := by rw [hP _ (by omega), relab_small N _ hb]
  have hv := vertsOf_relab N hN pr.1
  unfold vertsOf at hv
  have hinit : ((mapL N L).1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)])=
      (L.1.map (omap (relab N)), [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)].map (pmap (relab N))) := by
    simp only [mapL, List.map_cons, List.map_nil, pmap, relab_small N _ ha, relab_small N _ hb]
  have hf := fold_relab N hN P P1 hP (P1 pr.2.1) (sub2 (P1 pr.2.2) (P1 pr.2.1)) _ (vertsOf_lt pr.1)
    (L.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)]) hL
  unfold vertsOf at hf
  simp only [] at hf
  unfold reflectPart
  simp only []
  rw [hPa, hPb, hv, hinit, hf.1]
  refine ⟨?_, hf.2⟩
  unfold mapL
  simp only [List.length_map, List.map_map, List.map_append, List.map_cons, List.map_nil]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only []
  apply List.map_congr_left
  intro q _
  simp only [Function.comp]
  split
  · rw [getD_tmap, mapTri_relab N hN]
  · rw [getD_tmap]

include hN hP in
/-- **The layout for `N` sources is the relabelled one-source layout.** -/
theorem layoutOf_relab (e : List Bool) :
    layoutOf P N e=mapL N (layoutOf P1 1 e) ∧ OrigOK (layoutOf P1 1 e) := by
  unfold layoutOf
  simp only []
  rw [lowerParts_eq N e, extFaces_relab N hN]
  have hr : (lowerParts 1 e).map (partRim N)=(lowerParts 1 e).map (partRim 1) :=
    List.map_congr_left (fun q _ => partRim_eq N q)
  rw [hr]
  have h0 : (([], (extFaces 1).map (tmap (relab N)), []) : LayoutState)=mapL N ([], extFaces 1, []) := rfl
  rw [h0]
  apply foldl_sim _ _ (mapL N) OrigOK _ _ (by intro po hpo; simp at hpo)
  intro pr st hpr hst
  have h2 : pr.2∈(lowerParts 1 e).map (partRim 1) := (List.of_mem_zip hpr).2
  obtain ⟨q, _, hq⟩ := List.mem_map.mp h2
  have hs := partRim_small 1 q
  have hs' : pr.2.1<285 ∧ pr.2.2<285 := by rw [← hq]; exact hs
  exact reflectPart_relab N hN P P1 hP st hst pr hs'.1 hs'.2

end Layout

/-! ## 5. Points, heights, gradients, hinges, propagation -/

section Field
variable (N : Nat) (hN : 1≤N) (P P1 : Nat → Q2) (Hh H1 : Nat → Rat)
  (hP : ∀ v, v<901+1 → P1 v=P (relab N v)) (hH : ∀ v, v<901+1 → H1 v=Hh (relab N v))
  (L : LayoutState) (hL : OrigOK L)

include hN hP in
theorem lP_relab (i : Nat) : lP P N (mapL N L) (relab N i)=lP P1 1 L i := by
  unfold lP lpt
  by_cases hi : i<901+1
  · rw [ite_eq_left ((relab_lt_iff N hN i).mpr hi), ite_eq_left hi, hP i hi]
  · rw [ite_eq_right (fun h => hi ((relab_lt_iff N hN i).mp h)), ite_eq_right hi, relab_big N i (by omega)]
    have hk : i+N-1-(901+N)=i-(901+1) := by omega
    rw [hk]
    have hd : (((0,0),0) : Q2 × Nat)=omap (relab N) ((0,0),0) := by
      simp only [omap, relab_small N 0 (by omega)]
    unfold mapL
    simp only []
    rw [hd, getD_map']
    rfl

include hN in
theorem lorig_relab (i : Nat) : lorig N (mapL N L) (relab N i)=relab N (lorig 1 L i) := by
  unfold lorig
  by_cases hi : i<901+1
  · rw [ite_eq_left ((relab_lt_iff N hN i).mpr hi), ite_eq_left hi]
  · rw [ite_eq_right (fun h => hi ((relab_lt_iff N hN i).mp h)), ite_eq_right hi, relab_big N i (by omega)]
    have hk : i+N-1-(901+N)=i-(901+1) := by omega
    rw [hk]
    have hd : (((0,0),0) : Q2 × Nat)=omap (relab N) ((0,0),0) := by
      simp only [omap, relab_small N 0 (by omega)]
    unfold mapL
    simp only []
    rw [hd, getD_map']
    rfl

include hL in
theorem lorig_lt (i : Nat) : lorig 1 L i<901+1 := by
  unfold lorig
  split
  · assumption
  · rw [List.getD_eq_getElem?_getD]
    cases h : L.1[i-(901+1)]? with
    | none => simp only [Option.getD_none]; omega
    | some po => simp only [Option.getD_some]; exact hL po (List.mem_of_getElem? h)

include hN hH hL in
theorem lH_relab (i : Nat) : lH Hh N (mapL N L) (relab N i)=lH H1 1 L i := by
  unfold lH
  rw [lorig_relab N hN L i, hH _ (lorig_lt L hL i)]

theorem lface_relab (q : Nat) : lface (mapL N L) q=tmap (relab N) (lface L q) := by
  unfold lface mapL
  exact getD_tmap N _ q

include hN hP hH hL in
theorem capG_relab (q : Nat) : capG P Hh N (mapL N L) q=capG P1 H1 1 L q := by
  unfold capG gradient
  rw [lface_relab N L q]
  simp only [tmap]
  rw [lP_relab N hN P P1 hP L, lP_relab N hN P P1 hP L, lP_relab N hN P P1 hP L,
    lH_relab N hN Hh H1 hH L hL, lH_relab N hN Hh H1 hH L hL, lH_relab N hN Hh H1 hH L hL]

include hN hP hH hL in
theorem capS_relab : capS P Hh N (mapL N L)=capS P1 H1 1 L := by
  funext q p
  unfold capS
  rw [capG_relab N hN P P1 Hh H1 hP hH L hL q]

include hN hP hH hL in
theorem fieldAt_relab : fieldAt P Hh N (mapL N L)=fieldAt P1 H1 1 L := by
  funext q fld p
  unfold fieldAt
  rw [capS_relab N hN P P1 Hh H1 hP hH L hL]

theorem lexLe_relab (hN : 1≤N) (a b : Nat × Nat) : lexLe (pmap (relab N) a) (pmap (relab N) b)=lexLe a b := by
  unfold lexLe pmap
  have h1 : decide (relab N a.1<relab N b.1)=decide (a.1<b.1) := decide_eq_decide.mpr (relab_lt N hN _ _)
  have h2 : (relab N a.1==relab N b.1)=(a.1==b.1) := by
    by_cases h : a.1=b.1
    · simp [h]
    · have : relab N a.1≠relab N b.1 := fun he => h (relab_inj N hN _ _ he)
      rw [beq_eq_false_iff_ne.mpr this, beq_eq_false_iff_ne.mpr h]
  have h3 : decide (relab N a.2≤relab N b.2)=decide (a.2≤b.2) := decide_eq_decide.mpr (relab_le N hN _ _)
  rw [h1, h2, h3]

include hN in
/-- The selected hinges for `N` sources are the relabelled one-source hinges. -/
theorem selectedHinges_relab (e : List Bool) :
    selectedHinges N e (mapL N L)=(selectedHinges 1 e L).map (hmap (relab N)) := by
  unfold selectedHinges
  simp only []
  rw [lowerParts_eq N e, List.map_mergeSort (s:=fun p q => lexLe p.2.2 q.2.2)
    (fun a _ b _ => by unfold hmap; simp only []; rw [lexLe_relab N hN])]
  refine congrArg (fun (l : List (Nat × Nat × (Nat × Nat))) => l.mergeSort (fun p q => lexLe p.2.2 q.2.2)) ?_
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  have hlab : shiftPair N (E0 x)=pmap (relab N) (shiftPair 1 (E0 x)) := by
    unfold shiftPair pmap
    rw [relab_shift N hN, relab_shift N hN]
  rw [hlab]
  split
  · have hmp : (mapL N L).2.2.getD (partIdx (lowerParts 1 e) (I0 x).1) []=
        (L.2.2.getD (partIdx (lowerParts 1 e) (I0 x).1) []).map (pmap (relab N)) := by
      unfold mapL
      simp only []
      have : ([] : List (Nat × Nat))=List.map (pmap (relab N)) [] := rfl
      rw [this, getD_map']
      rfl
    rw [hmp]
    have e1 : (pmap (relab N) (shiftPair 1 (E0 x))).1=relab N (shiftPair 1 (E0 x)).1 := rfl
    have e2 : (pmap (relab N) (shiftPair 1 (E0 x))).2=relab N (shiftPair 1 (E0 x)).2 := rfl
    rw [e1, e2, lookup_map_inj (relab N) (relab_inj N hN), lookup_map_inj (relab N) (relab_inj N hN),
      Option.getD_map, Option.getD_map, relab_min N hN, relab_max N hN]
    rfl
  · rfl

theorem adjOf_relab (sel : List (Nat × Nat × (Nat × Nat))) (f : Nat) :
    adjOf (sel.map (hmap (relab N))) f=(adjOf sel f).map (fun gab => (gab.1, relab N gab.2.1, relab N gab.2.2)) := by
  unfold adjOf
  rw [List.filterMap_map, List.map_filterMap]
  apply filterMap_congr'
  intro h _
  simp only [Function.comp, hmap, pmap]
  by_cases h1 : h.1=f
  · simp [h1]
  · by_cases h2 : h.2.1=f
    · simp [h1, h2]
    · simp [h1, h2]

include hN hP hH hL in
theorem propStep_relab (sel : List (Nat × Nat × (Nat × Nat))) (st : List (Option (Rat × Q2)) × List Nat) :
    propStep P Hh N (mapL N L) (sel.map (hmap (relab N))) st=propStep P1 H1 1 L sel st := by
  unfold propStep
  split
  · rfl
  · rename_i f rest _
    show List.foldl (stepWith (fieldAt P Hh N (mapL N L) f ((st.1.getD f none).getD (0,(0,0))))
        (capS P Hh N (mapL N L)) (lP P N (mapL N L))) (st.1, rest) (adjOf (sel.map (hmap (relab N))) f)=
      List.foldl (stepWith (fieldAt P1 H1 1 L f ((st.1.getD f none).getD (0,(0,0))))
        (capS P1 H1 1 L) (lP P1 1 L)) (st.1, rest) (adjOf sel f)
    rw [fieldAt_relab N hN P P1 Hh H1 hP hH L hL, capS_relab N hN P P1 Hh H1 hP hH L hL, adjOf_relab,
      List.foldl_map]
    apply foldl_congr_mem
    intro acc gab _
    unfold stepWith
    simp only []
    rw [lP_relab N hN P P1 hP L, lP_relab N hN P P1 hP L]

include hN hP hH hL in
theorem propagate_relab (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat) :
    propagate P Hh N (mapL N L) (sel.map (hmap (relab N))) root=propagate P1 H1 1 L sel root := by
  unfold propagate
  have : propStep P Hh N (mapL N L) (sel.map (hmap (relab N)))=propStep P1 H1 1 L sel :=
    funext (propStep_relab N hN P P1 Hh H1 hP hH L hL sel)
  rw [this]

end Field

/-! ## 6. `x1Of` split into its parts -/

/-- The flat layout triangles of `x1Of`. -/
def triOf (P : Nat → Q2) (N : Nat) (e : List Bool) (q : Nat) : List Q2 :=
  (triList (lface (layoutOf P N e) q)).map (lP P N (layoutOf P N e))

/-- The field of `x1Of` (the `field` binding), with its ingredients as parameters. -/
def fieldWith (lp : Nat → Q2) (prop : Nat → List (Option (Rat × Q2))) (ph : List (Rat × Q2))
    (cs : Nat → Q2 → Q2) (q : Nat) : Option (Rat × Q2) :=
  let bridges := [0,1,2].map (fun c => (I0 (portIdx c)).1)
  let comps := [0,1,2].map (fun i => prop (bridges.getD i 0))
  ([0,1,2].find? (fun i => ((comps.getD i []).getD q none).isSome)).map (fun i =>
    let fl := (((comps.getD i []).getD q none).getD (0,(0,0)))
    let phi := ph.getD i (0,(0,0))
    let root := bridges.getD i 0
    let off := sub2 phi.2 (cs root (lp i))
    (fl.1+phi.1, add2 fl.2 off))

/-- The field of `x1Of`. -/
def fieldOf (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool) :
    Nat → Option (Rat × Q2) :=
  fieldWith (lP P N (layoutOf P N e))
    (propagate P Hh N (layoutOf P N e) (selectedHinges N e (layoutOf P N e)))
    (sourcePhases (lP P N (layoutOf P N e)) nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2))
    (capS P Hh N (layoutOf P N e))

/-- The nominal values of `x1Of` (the `value` binding; `= nominalValue`, `rfl`). -/
def valueOf (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool) (q k : Nat) : Q2 :=
  fieldAt P Hh N (layoutOf P N e) q ((fieldOf P Hh nu O N e q).getD (0,(0,0)))
    (lP P N (layoutOf P N e) ((triList (lface (layoutOf P N e) q)).getD k 0))

/-- The hinge-consistency conjunct of `x1Of`. -/
def hingeOf (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool) : Bool :=
  (selectedHinges N e (layoutOf P N e)).all (fun h => [h.2.2.1, h.2.2.2].all (fun v =>
    valueOf P Hh nu O N e h.1 ((triList (lface (layoutOf P N e) h.1)).idxOf v)==
      valueOf P Hh nu O N e h.2.1 ((triList (lface (layoutOf P N e) h.2.1)).idxOf v)))

/-- The remaining (combinatorial and flat) conjuncts of `x1Of`, with the triangles, the field, the
values and the hinge test as parameters. -/
def x1Core (tri : Nat → List Q2) (field : Nat → Option (Rat × Q2)) (value : Nat → Nat → Q2)
    (hinge : Bool) (N : Nat) (e : List Bool) : Bool :=
  let bridges := [0,1,2].map (fun c => (I0 (portIdx c)).1)
  let parts := (ufTreeParts 1797 allList (selEdges N e allV)).getD []
  let inB := fun q => partIdx parts q==partIdx parts (bridges.getD 0 0)
  parts.length==3 &&
  (partIdx parts (bridges.getD 0 0)!=partIdx parts (bridges.getD 1 0)) &&
  (partIdx parts (bridges.getD 0 0)!=partIdx parts (bridges.getD 2 0)) &&
  (partIdx parts (bridges.getD 1 0)!=partIdx parts (bridges.getD 2 0)) &&
  (List.range 1797).all (fun q => decide (0<det2 (sub2 ((tri q).getD 1 (0,0)) ((tri q).getD 0 (0,0)))
    (sub2 ((tri q).getD 2 (0,0)) ((tri q).getD 0 (0,0))))) &&
  (List.range 1797).all (fun q => (field q).isSome) &&
  hinge &&
  (List.range 1797).all (fun f => inB f || (List.range 1797).all (fun g => !inB g ||
    acceptFirstOrder (classifyPair (tri f) (tri g))
      (fun r => det2 r.2.2 (sub2 (value g r.2.1) (value f r.1)))))

/-- **`x1Of` split into its parts** (definitional). -/
theorem x1Of_eq_core (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool) :
    x1Of P Hh nu O N e=x1Core (triOf P N e) (fieldOf P Hh nu O N e) (valueOf P Hh nu O N e)
      (hingeOf P Hh nu O N e) N e := rfl

theorem valueOf_eq_nominal (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool) :
    valueOf P Hh nu O N e=nominalValue P Hh nu O N e := rfl

theorem x1Core_N (tri : Nat → List Q2) (field : Nat → Option (Rat × Q2)) (value : Nat → Nat → Q2)
    (hinge : Bool) (N : Nat) (e : List Bool) : x1Core tri field value hinge N e=x1Core tri field value hinge 1 e := by
  unfold x1Core; rw [selEdges_eq N e allV]

theorem fieldWith_congr (lp lp' : Nat → Q2) (prop : Nat → List (Option (Rat × Q2))) (ph : List (Rat × Q2))
    (cs : Nat → Q2 → Q2) (h012 : ∀ i, i<3 → lp i=lp' i) : fieldWith lp prop ph cs=fieldWith lp' prop ph cs := by
  funext q
  unfold fieldWith
  simp only []
  generalize hfind : List.find? _ [0,1,2] = r
  cases r with
  | none => rfl
  | some i =>
    have hi : i∈[0,1,2] := List.mem_of_find?_eq_some hfind
    have hi3 : i<3 := by simp at hi; omega
    simp only [Option.map_some]
    rw [h012 i hi3]

/-! ## 7. Relabelling `x1Of` to one source -/

section Relabel
variable (N : Nat) (hN : 1≤N) (P P1 : Nat → Q2) (Hh H1 : Nat → Rat)
  (hP : ∀ v, v<901+1 → P1 v=P (relab N v)) (hH : ∀ v, v<901+1 → H1 v=Hh (relab N v))
  (nu : Rat) (O : Q2) (e : List Bool)

include hN hP in
theorem triOf_relab : triOf P N e=triOf P1 1 e := by
  funext q
  unfold triOf
  obtain ⟨hL, _⟩ := layoutOf_relab N hN P P1 hP e
  rw [hL, lface_relab N, triList_tmap, List.map_map]
  apply List.map_congr_left
  intro v _
  exact lP_relab N hN P P1 hP _ v

theorem lP_small (N : Nat) (L : LayoutState) (Q : Nat → Q2) (i : Nat) (hi : i<3) : lP Q N (mapL N L) i=lP Q N (mapL N L) (relab N i) := by
  rw [relab_small N i (by omega)]

include hN hP hH in
theorem fieldOf_relab : fieldOf P Hh nu O N e=fieldOf P1 H1 nu O 1 e := by
  unfold fieldOf
  obtain ⟨hL, hO⟩ := layoutOf_relab N hN P P1 hP e
  rw [hL, selectedHinges_relab N hN _ e,
    funext (propagate_relab N hN P P1 Hh H1 hP hH _ hO (selectedHinges 1 e (layoutOf P1 1 e))),
    capS_relab N hN P P1 Hh H1 hP hH _ hO]
  have h012 : ∀ i, i<3 → lP P N (mapL N (layoutOf P1 1 e)) i=lP P1 1 (layoutOf P1 1 e) i := by
    intro i hi
    rw [lP_small N _ P i hi, lP_relab N hN P P1 hP]
  rw [sourcePhases_congr _ (lP P1 1 (layoutOf P1 1 e)) (h012 0 (by omega)) (h012 1 (by omega)) (h012 2 (by omega)),
    fieldWith_congr _ _ _ _ _ h012]

include hN hP hH in
theorem valueOf_relab : valueOf P Hh nu O N e=valueOf P1 H1 nu O 1 e := by
  funext q k
  unfold valueOf
  rw [fieldOf_relab N hN P P1 Hh H1 hP hH nu O e]
  obtain ⟨hL, hO⟩ := layoutOf_relab N hN P P1 hP e
  rw [hL, fieldAt_relab N hN P P1 Hh H1 hP hH _ hO, lface_relab N, triList_tmap]
  have h0 : (0 : Nat)=relab N 0 := (relab_small N 0 (by omega)).symm
  rw [h0, getD_map', lP_relab N hN P P1 hP, ← h0]

include hN hP hH in
theorem hingeOf_relab : hingeOf P Hh nu O N e=hingeOf P1 H1 nu O 1 e := by
  unfold hingeOf
  rw [valueOf_relab N hN P P1 Hh H1 hP hH nu O e]
  obtain ⟨hL, _⟩ := layoutOf_relab N hN P P1 hP e
  rw [hL, selectedHinges_relab N hN _ e, List.all_map]
  apply congrArg
  funext h
  simp only [Function.comp, hmap, pmap, lface_relab N, triList_tmap]
  rw [show [relab N h.2.2.1, relab N h.2.2.2]=[h.2.2.1, h.2.2.2].map (relab N) from rfl, List.all_map]
  apply congrArg
  funext v
  simp only [Function.comp_apply]
  rw [idxOf_map_inj (relab N) (relab_inj N hN), idxOf_map_inj (relab N) (relab_inj N hN)]

include hN hP hH in
/-- **X1 for `N` sources is X1 for one source** with the points and heights read through `relab N`. -/
theorem x1Of_relabel : x1Of P Hh nu O N e=x1Of P1 H1 nu O 1 e := by
  rw [x1Of_eq_core, x1Of_eq_core, x1Core_N, triOf_relab N hN P P1 hP e,
    fieldOf_relab N hN P P1 Hh H1 hP hH nu O e, valueOf_relab N hN P P1 Hh H1 hP hH nu O e,
    hingeOf_relab N hN P P1 Hh H1 hP hH nu O e]

end Relabel

/-! ## 8. Source-blindness of `x1Of` (from HGT's lemmas) -/

section Congr
variable (P P' : Nat → Q2) (H H' : Nat → Rat) (N : Nat) (e : List Bool)
  (hP : ∀ v, NotSrc N v → P v=P' v) (hH : ∀ v, NotSrc N v → H v=H' v) (nu : Rat) (O : Q2)

include hP in
theorem triOf_congr : triOf P N e=triOf P' N e := by
  funext q
  unfold triOf
  rw [← layoutOf_congr P P' N e hP]
  apply List.map_congr_left
  intro v hv
  exact lP_congr P P' N e hP v (lface_good P N e q v hv)

include hP hH in
theorem fieldOf_congr : fieldOf P H nu O N e=fieldOf P' H' nu O N e := by
  unfold fieldOf
  rw [← layoutOf_congr P P' N e hP]
  have hsel := selectedHinges_good N e _ (layout_inv P N e)
  rw [funext (propagate_congr P P' H H' N e hP hH _ hsel), capS_congr P P' H H' N e hP hH]
  have h012 : ∀ i, i<3 → lP P N (layoutOf P N e) i=lP P' N (layoutOf P N e) i :=
    fun i hi => lP_congr P P' N e hP i (small_good N i hi)
  rw [sourcePhases_congr _ (lP P' N (layoutOf P N e)) (h012 0 (by omega)) (h012 1 (by omega)) (h012 2 (by omega)),
    fieldWith_congr _ _ _ _ _ h012]

include hP hH in
theorem valueOf_congr : valueOf P H nu O N e=valueOf P' H' nu O N e := by
  funext q k
  rw [valueOf_eq_nominal, valueOf_eq_nominal, nominalValue_congr P P' H H' N e hP hH nu O q k]

include hP hH in
theorem hingeOf_congr : hingeOf P H nu O N e=hingeOf P' H' nu O N e := by
  unfold hingeOf
  rw [valueOf_congr P P' H H' N e hP hH nu O, ← layoutOf_congr P P' N e hP]

include hP hH in
/-- **`x1Of` reads the points and heights only off the sources.** -/
theorem x1Of_congr : x1Of P H nu O N e=x1Of P' H' nu O N e := by
  rw [x1Of_eq_core, x1Of_eq_core, triOf_congr P P' N e hP, fieldOf_congr P P' H H' N e hP hH nu O,
    valueOf_congr P P' H H' N e hP hH nu O, hingeOf_congr P P' H H' N e hP hH nu O]

end Congr

/-- **X1 for `N` sources equals X1 for one source**, the one source label `285` excluded. -/
theorem x1Of_to_one (N : Nat) (hN : 1≤N) (P P1 : Nat → Q2) (Hh H1 : Nat → Rat)
    (hP : ∀ v, v<901+1 → v≠285 → P1 v=P (relab N v)) (hH : ∀ v, v<901+1 → v≠285 → H1 v=Hh (relab N v))
    (nu : Rat) (O : Q2) (e : List Bool) : x1Of P Hh nu O N e=x1Of P1 H1 nu O 1 e := by
  let P2 : Nat → Q2 := fun v => if v=285 then P (relab N 285) else if v<901+1 then P (relab N v) else P1 v
  let H2 : Nat → Rat := fun v => if v=285 then Hh (relab N 285) else if v<901+1 then Hh (relab N v) else H1 v
  have hP2 : ∀ v, v<901+1 → P2 v=P (relab N v) := by
    intro v hv
    show (if v=285 then P (relab N 285) else if v<901+1 then P (relab N v) else P1 v)=P (relab N v)
    by_cases h : v=285
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h, ite_eq_left hv]
  have hH2 : ∀ v, v<901+1 → H2 v=Hh (relab N v) := by
    intro v hv
    show (if v=285 then Hh (relab N 285) else if v<901+1 then Hh (relab N v) else H1 v)=Hh (relab N v)
    by_cases h : v=285
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h, ite_eq_left hv]
  rw [x1Of_relabel N hN P P2 Hh H2 hP2 hH2 nu O e]
  apply x1Of_congr
  · intro v hv
    have h : v≠285 := by delta NotSrc at hv; omega
    show (if v=285 then P (relab N 285) else if v<901+1 then P (relab N v) else P1 v)=P1 v
    rw [ite_eq_right h]
    by_cases hv' : v<901+1
    · rw [ite_eq_left hv', hP v hv' h]
    · rw [ite_eq_right hv']
  · intro v hv
    have h : v≠285 := by delta NotSrc at hv; omega
    show (if v=285 then Hh (relab N 285) else if v<901+1 then Hh (relab N v) else H1 v)=H1 v
    rw [ite_eq_right h]
    by_cases hv' : v<901+1
    · rw [ite_eq_left hv', hH v hv' h]
    · rw [ite_eq_right hv']

/-! ## 9. X1 on `Con.reference`: one instance with an input-independent footprint -/

/-- One-source labels to `0`-source labels (the source `285` is sent to `284`; it is never read). -/
def un1 (v : Nat) : Nat := if v<285 then v else v-1


theorem x1_eq_local (Hc : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference Hc x=some o) (P0 : Nat → Q2) (H0 : Nat → Rat)
    (hFoot : ∀ w, w<901 → ((Con.refPoint o (SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) w)).x,
      (Con.refPoint o (SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) w)).y)=P0 w)
    (hHt : ∀ w, w<901 → (Con.refPoint o (SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) w)).z=H0 w)
    (e : List Bool) :
    x1 Hc x e=x1Of (fun v => P0 (un1 v)) (fun v => H0 (un1 v)) nuC circumC 1 e := by
  have hN : 1≤Interface.srcN x := by
    rw [Interface.srcN_of_parse hx]; exact SectionH.CountingExterior.ExteriorCount.nSrc_pos x src hx
  unfold x1
  rw [ho]
  simp only []
  have hrel : ∀ v, v<901+1 → v≠285 →
      relab (Interface.srcN x) v=SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) (un1 v) ∧ un1 v<901 := by
    intro v hv h
    unfold relab un1
    delta SectionC.FixedGuardConstruction.sourceShift
    by_cases h1 : v<285
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1]; omega
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (by omega)]; omega
  refine x1Of_to_one (Interface.srcN x) hN _ (fun v => P0 (un1 v)) _ (fun v => H0 (un1 v)) ?_ ?_ nuC circumC e
  · intro v hv h
    obtain ⟨h1, h2⟩ := hrel v hv h
    show P0 (un1 v)=_
    rw [h1, hFoot _ h2]
  · intro v hv h
    obtain ⟨h1, h2⟩ := hrel v hv h
    show H0 (un1 v)=_
    rw [h1, hHt _ h2]

end ConvexUnfolding.SectionI.CanB
