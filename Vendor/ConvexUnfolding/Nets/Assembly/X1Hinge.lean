module

public import ConvexUnfolding.Nets.Exterior.CrossAssembly
public import ConvexUnfolding.Nets.Assembly.RankTable

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# X1 hinge source: the reflected layout keeps the local incidences

`CrossAssembly.selectedHinges` takes the two faces of every retained hinge from the local face
pairs `I0 x` and only relabels the hinge; Python (`ExteriorLayout.__init__`) instead looks the
reflected label up in `incidence(self.faces)` of the reflected layout (`LightCap.E`,
`edge_index`, and `tree_parts(..., incidence(self.faces), self.retained)`).  Proved here:

* `reflect_mapOK` / `layout_linv`: every lower-tree map built by `reflectPart` fixes the rim
  ends, sends every other vertex of its part to a fresh index in its own block
  `[901+N+c_j, 901+N+c_{j+1})`, and is injective (**injectivity of each lower-tree reflection
  map**); the layout face `q` is `mapTri m_j (orig q)` for `q` in part `j`, and `orig q`
  otherwise;
* **`layout_incid`**: for every retained non-port label `x` (both faces source-free) the
  incidence of the label used by `selectedHinges` in the layout faces is exactly
  `[(I0 x).1, (I0 x).2]`, in the cases
  - both faces lower (`561 ≤`): unconditional (given that the lower `tree_parts` succeeded);
  - both faces upper: unconditional;
  - one upper and one lower face (then `x` is a rim hinge, `inc_spec`): under the hypothesis
    `hD6` that every lower part contains the lower face of exactly one rim (decode test D6).

Hence Python's `cap.E[edge_index[e]]` for the reflected label `e` of `x` is
`((I0 x).1, (I0 x).2, e)`, which is what `selectedHinges` uses.  -/

@[expose] public section

namespace ConvexUnfolding.SectionI.Ext.X1H

open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionC.HistoryPlan (mapLabels)

/-! ### Edges of mapped faces -/

theorem edgeOf_eq_iff (p q u v : Nat) : edgeOf p q=edgeOf u v ↔ (p=u ∧ q=v) ∨ (p=v ∧ q=u) := by
  unfold edgeOf; simp only [Prod.mk.injEq]; constructor <;> intro h <;> omega

theorem edge_beq_map (g : Nat → Nat) (S : List Nat) (hinj : ∀ x, x∈S → ∀ y, y∈S → g x=g y → x=y)
    (u v p q : Nat) (hu : u∈S) (hv : v∈S) (hp : p∈S) (hq : q∈S) :
    (edgeOf (g u) (g v)==edgeOf (g p) (g q))=(edgeOf u v==edgeOf p q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, edgeOf_eq_iff]
  constructor
  · rintro (⟨h1, h2⟩|⟨h1, h2⟩)
    · exact Or.inl ⟨hinj _ hu _ hp h1, hinj _ hv _ hq h2⟩
    · exact Or.inr ⟨hinj _ hu _ hq h1, hinj _ hv _ hp h2⟩
  · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- An injective relabelling keeps the incidence of a face with an edge. -/
theorem hasEdge_map (g : Nat → Nat) (S : List Nat) (hinj : ∀ x, x∈S → ∀ y, y∈S → g x=g y → x=y)
    (t : Tri) (ht : ∀ v, v∈triList t → v∈S) (u v : Nat) (hu : u∈S) (hv : v∈S) :
    hasEdge (g t.1, g t.2.1, g t.2.2) (edgeOf (g u) (g v))=hasEdge t (edgeOf u v) := by
  have h1 := ht t.1 (by simp [triList])
  have h2 := ht t.2.1 (by simp [triList])
  have h3 := ht t.2.2 (by simp [triList])
  unfold hasEdge
  simp only
  rw [edge_beq_map g S hinj u v _ _ hu hv h1 h2, edge_beq_map g S hinj u v _ _ hu hv h2 h3,
    edge_beq_map g S hinj u v _ _ hu hv h1 h3]

theorem hasEdge_ends (t : Tri) (u v : Nat) (h : hasEdge t (edgeOf u v)=true) :
    u∈triList t ∧ v∈triList t := by
  unfold hasEdge at h
  simp only [Bool.or_eq_true, beq_iff_eq, edgeOf_eq_iff] at h
  simp only [triList, List.mem_cons, List.mem_nil_iff, or_false]
  omega

/-- The value of a vertex map (Python `mapping[v]`, identity off the map). -/
def mpf (m : List (Nat × Nat)) (v : Nat) : Nat := (m.lookup v).getD v

theorem mapTri_eq (m : List (Nat × Nat)) (t : Tri) : mapTri m t=(mpf m t.1, mpf m t.2.1, mpf m t.2.2) := rfl

/-! ### One lower tree: the vertex map -/

theorem lookup_snoc (l : List (Nat × Nat)) (k w v : Nat) :
    (l++[(k, w)]).lookup v=match l.lookup v with | some x => some x | none => if v=k then some w else none := by
  induction l with
  | nil =>
    simp only [List.nil_append, List.lookup]
    by_cases h : v=k
    · subst h; simp
    · rw [show (v==k)=false from beq_eq_false_iff_ne.mpr h]; simp [h]
  | cons p l ih =>
    obtain ⟨k', w'⟩ := p
    simp only [List.cons_append, List.lookup]
    cases hv : (v==k') <;> simp [ih]

/-- The step of Python's vertex loop (`mapping[v] = len(pp)`). -/
def stepF (pt : Nat → Q2) (nv : Nat) (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) :
    List (Q2 × Nat) × List (Nat × Nat) :=
  if (acc.2.lookup v).isSome then acc else (acc.1++[(pt v, v)], acc.2++[(v, nv+acc.1.length)])

/-- Invariant of the vertex loop: rim ends fixed, other values fresh in `[lo, nv + #points)`,
injective. -/
def StepInv (a b nv lo : Nat) (acc : List (Q2 × Nat) × List (Nat × Nat)) : Prop :=
  acc.2.lookup a=some a ∧ acc.2.lookup b=some b ∧
  (∀ v w, acc.2.lookup v=some w → (v=a ∧ w=a) ∨ (v=b ∧ w=b) ∨ (v≠a ∧ v≠b ∧ lo≤w ∧ w<nv+acc.1.length)) ∧
  (∀ v v' w, acc.2.lookup v=some w → acc.2.lookup v'=some w → v=v') ∧ lo≤nv+acc.1.length

theorem stepInv_init (pts : List (Q2 × Nat)) (a b nv : Nat) (hab : a≠b) (ha : a<nv) (hb : b<nv) :
    StepInv a b nv (nv+pts.length) (pts, [(a,a),(b,b)]) := by
  have hl : ∀ v, [(a,a),(b,b)].lookup v=if v=a then some a else if v=b then some b else none := by
    intro v
    simp only [List.lookup]
    by_cases h1 : v=a
    · subst h1; simp
    · rw [show (v==a)=false from beq_eq_false_iff_ne.mpr h1]
      by_cases h2 : v=b
      · subst h2; simp [h1]
      · rw [show (v==b)=false from beq_eq_false_iff_ne.mpr h2]; simp [h1, h2]
  have hc : ∀ v w, [(a,a),(b,b)].lookup v=some w → (v=a ∧ w=a) ∨ (v=b ∧ w=b) := by
    intro v w h
    rw [hl] at h
    by_cases h1 : v=a
    · subst h1; simp at h; omega
    · by_cases h2 : v=b
      · subst h2; simp [h1] at h; omega
      · simp [h1, h2] at h
  simp only [StepInv]
  refine ⟨by rw [hl]; simp, by rw [hl]; simp [Ne.symm hab], fun v w h => ?_, fun v v' w h h' => ?_, by omega⟩
  · rcases hc v w h with h1|h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · rcases hc v w h with h1|h1 <;> rcases hc v' w h' with h2|h2 <;> omega

theorem stepInv_step (pt : Nat → Q2) (a b nv lo : Nat) (ha : a<nv) (hb : b<nv)
    (acc : List (Q2 × Nat) × List (Nat × Nat)) (h : StepInv a b nv lo acc) (v : Nat) :
    StepInv a b nv lo (stepF pt nv acc v) ∧
    (∀ u, (acc.2.lookup u).isSome → (stepF pt nv acc v).2.lookup u=acc.2.lookup u) ∧
    ((stepF pt nv acc v).2.lookup v).isSome ∧ acc.1.length≤(stepF pt nv acc v).1.length := by
  obtain ⟨hA, hB, hR, hI, hlo⟩ := h
  by_cases hs : (acc.2.lookup v).isSome
  · rw [show stepF pt nv acc v=acc by unfold stepF; simp [hs]]
    exact ⟨⟨hA, hB, hR, hI, hlo⟩, fun _ _ => rfl, hs, Nat.le_refl _⟩
  · rw [show stepF pt nv acc v=(acc.1++[(pt v, v)], acc.2++[(v, nv+acc.1.length)]) by unfold stepF; simp [hs]]
    have hnone : acc.2.lookup v=none := by
      cases h' : acc.2.lookup v
      · rfl
      · rw [h'] at hs; simp at hs
    have hva : v≠a := fun e => by subst e; rw [hA] at hnone; cases hnone
    have hvb : v≠b := fun e => by subst e; rw [hB] at hnone; cases hnone
    have hl : ∀ u, (acc.2++[(v, nv+acc.1.length)]).lookup u=
        match acc.2.lookup u with | some x => some x | none => if u=v then some (nv+acc.1.length) else none :=
      fun u => lookup_snoc _ _ _ u
    have hold : ∀ u w, (acc.2++[(v, nv+acc.1.length)]).lookup u=some w →
        acc.2.lookup u=some w ∨ (u=v ∧ w=nv+acc.1.length) := by
      intro u w hu
      rw [hl] at hu
      cases h' : acc.2.lookup u with
      | some x => rw [h'] at hu; exact Or.inl hu
      | none =>
        rw [h'] at hu
        by_cases huv : u=v
        · simp [huv] at hu; exact Or.inr ⟨huv, hu.symm⟩
        · simp [huv] at hu
    refine ⟨⟨by rw [hl, hA], by rw [hl, hB], fun u w hu => ?_, fun u u' w hu hu' => ?_, ?_⟩,
      fun u hu => ?_, by rw [hl, hnone]; simp, by simp⟩
    · rcases hold u w hu with h1|⟨rfl, rfl⟩
      · rcases hR u w h1 with h2|h2|h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · simp only [List.length_append, List.length_singleton]; omega
      · simp only [List.length_append, List.length_singleton]; omega
    · rcases hold u w hu with h1|⟨rfl, rfl⟩ <;> rcases hold u' _ hu' with h2|⟨rfl, h3⟩
      · exact hI u u' w h1 h2
      · rcases hR u _ h1 with h4|h4|h4 <;> omega
      · rcases hR u' _ h2 with h4|h4|h4 <;> omega
      · rfl
    · simp only [List.length_append, List.length_singleton]; omega
    · cases h' : acc.2.lookup u with
      | none => rw [h'] at hu; simp at hu
      | some x => rw [hl, h']

theorem stepInv_fold (pt : Nat → Q2) (a b nv lo : Nat) (ha : a<nv) (hb : b<nv) :
    ∀ (vs : List Nat) (acc : List (Q2 × Nat) × List (Nat × Nat)), StepInv a b nv lo acc →
      StepInv a b nv lo (vs.foldl (stepF pt nv) acc) ∧
      (∀ v, v∈vs → ((vs.foldl (stepF pt nv) acc).2.lookup v).isSome) ∧
      acc.1.length≤(vs.foldl (stepF pt nv) acc).1.length
  | [], acc, h => ⟨h, fun _ hv => absurd hv (by simp), Nat.le_refl _⟩
  | v::vs, acc, h => by
    obtain ⟨h1, _, h3, h4⟩ := stepInv_step pt a b nv lo ha hb acc h v
    obtain ⟨g1, g2, g3⟩ := stepInv_fold pt a b nv lo ha hb vs _ h1
    refine ⟨g1, fun u hu => ?_, by simp only [List.foldl_cons]; omega⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hu with rfl|hu'
    · -- the value of `u` persists through the remaining steps
      have keep : ∀ (ws : List Nat) (acc' : List (Q2 × Nat) × List (Nat × Nat)), StepInv a b nv lo acc' →
          (acc'.2.lookup u).isSome → ((ws.foldl (stepF pt nv) acc').2.lookup u).isSome := by
        intro ws
        induction ws with
        | nil => intro acc' _ hs; exact hs
        | cons w ws ih =>
          intro acc' hacc hs
          obtain ⟨k1, k2, _, _⟩ := stepInv_step pt a b nv lo ha hb acc' hacc w
          exact ih _ k1 (by rw [k2 u hs]; exact hs)
      exact keep vs _ h1 h3
    · exact g2 u hu'

/-! ### One lower tree: `reflectPart` -/

/-- Python `sorted({v for f in part for v in original_faces[f]})`. -/
def vertsOf (orig : List Tri) (part : List Nat) : List Nat :=
  ((part.flatMap (fun q => triList (orig.getD q (0,0,0)))).mergeSort (fun x y => decide (x≤y))).eraseDups

theorem mem_vertsOf (orig : List Tri) (part : List Nat) (q : Nat) (hq : q∈part) (v : Nat)
    (hv : v∈triList (orig.getD q (0,0,0))) : v∈vertsOf orig part := by
  unfold vertsOf
  rw [List.mem_eraseDups, List.mem_mergeSort, List.mem_flatMap]
  exact ⟨q, hq, hv⟩

/-- The vertex map of a lower tree and its properties. -/
def MapOK (orig : List Tri) (part : List Nat) (a b lo hi : Nat) (m : List (Nat × Nat)) : Prop :=
  (∀ q, q∈part → ∀ v, v∈triList (orig.getD q (0,0,0)) → (m.lookup v).isSome) ∧
  (∀ v w, m.lookup v=some w → (v=a ∧ w=a) ∨ (v=b ∧ w=b) ∨ (v≠a ∧ v≠b ∧ lo≤w ∧ w<hi)) ∧
  (∀ v v' w, m.lookup v=some w → m.lookup v'=some w → v=v')

theorem reflectPart_eq (P : Nat → Q2) (nv : Nat) (orig : List Tri) (st : LayoutState)
    (pr : List Nat × (Nat × Nat)) :
    reflectPart P nv orig st pr=
      let res := (vertsOf orig pr.1).foldl
        (stepF (fun v => reflectPt (P pr.2.1) (sub2 (P pr.2.2) (P pr.2.1)) (P v)) nv)
        (st.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)])
      (res.1, (List.range st.2.1.length).map (fun q =>
        if pr.1.contains q then mapTri res.2 (orig.getD q (0,0,0)) else st.2.1.getD q (0,0,0)), st.2.2++[res.2]) :=
  rfl

theorem reflect_mapOK (P : Nat → Q2) (nv : Nat) (orig : List Tri) (st : LayoutState)
    (pr : List Nat × (Nat × Nat)) (hab : pr.2.1≠pr.2.2) (ha : pr.2.1<nv) (hb : pr.2.2<nv) :
    MapOK orig pr.1 pr.2.1 pr.2.2 (nv+st.1.length) (nv+(reflectPart P nv orig st pr).1.length)
      ((reflectPart P nv orig st pr).2.2.getLast?.getD []) ∧
    st.1.length≤(reflectPart P nv orig st pr).1.length := by
  rw [reflectPart_eq]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
  obtain ⟨⟨_, _, hR, hI, _⟩, hall, hlen⟩ := stepInv_fold
    (fun v => reflectPt (P pr.2.1) (sub2 (P pr.2.2) (P pr.2.1)) (P v)) pr.2.1 pr.2.2 nv (nv+st.1.length) ha hb
    (vertsOf orig pr.1) _ (stepInv_init st.1 pr.2.1 pr.2.2 nv hab ha hb)
  exact ⟨⟨fun q hq v hv => hall v (mem_vertsOf orig pr.1 q hq v hv), hR, hI⟩, hlen⟩

/-! ### All lower trees: the layout invariant -/

abbrev dflt : List Nat × (Nat × Nat) := ([], (0,0))

/-- Layout state after the lower trees `done`: faces, maps, and fresh blocks `[nv+c j, nv+c (j+1))`. -/
def LInv (nv : Nat) (orig : List Tri) (done : List (List Nat × (Nat × Nat))) (st : LayoutState) : Prop :=
  st.2.1.length=orig.length ∧ st.2.2.length=done.length ∧
  (∀ q, q<orig.length → (∀ j, j<done.length → (done.getD j dflt).1.contains q=false) →
    st.2.1.getD q (0,0,0)=orig.getD q (0,0,0)) ∧
  (∀ j, j<done.length → ∀ q, q<orig.length → (done.getD j dflt).1.contains q=true →
    st.2.1.getD q (0,0,0)=mapTri (st.2.2.getD j []) (orig.getD q (0,0,0))) ∧
  ∃ c : Nat → Nat, c 0=0 ∧ c done.length=st.1.length ∧ (∀ j, j<done.length → c j≤c (j+1)) ∧
    ∀ j, j<done.length → MapOK orig (done.getD j dflt).1 (done.getD j dflt).2.1 (done.getD j dflt).2.2
      (nv+c j) (nv+c (j+1)) (st.2.2.getD j [])

theorem getD_append_lt {α : Type} (l l' : List α) (i : Nat) (d : α) (h : i<l.length) :
    (l++l').getD i d=l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_eq {α : Type} (l : List α) (a : α) (d : α) : (l++[a]).getD l.length d=a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]; simp

theorem getD_range_map {α : Type} (n : Nat) (f : Nat → α) (q : Nat) (d : α) (h : q<n) :
    ((List.range n).map f).getD q d=f q := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

theorem ite_le_pos (c : Nat → Nat) (n r j : Nat) (h : j≤n) : (if j≤n then c j else r)=c j := by simp [h]
theorem ite_le_neg (c : Nat → Nat) (n r j : Nat) (h : ¬j≤n) : (if j≤n then c j else r)=r := by simp [h]

theorem linv_init (nv : Nat) (orig : List Tri) : LInv nv orig [] ([], orig, []) :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun _ hj => absurd hj (by simp), fun _ => 0, rfl, rfl,
    fun _ hj => absurd hj (by simp), fun _ hj => absurd hj (by simp)⟩

theorem linv_step (P : Nat → Q2) (nv : Nat) (orig : List Tri) (done : List (List Nat × (Nat × Nat)))
    (st : LayoutState) (pr : List Nat × (Nat × Nat)) (h : LInv nv orig done st)
    (hdis : ∀ j, j<done.length → ∀ q, (done.getD j dflt).1.contains q=true → pr.1.contains q=false)
    (hab : pr.2.1≠pr.2.2) (ha : pr.2.1<nv) (hb : pr.2.2<nv) :
    LInv nv orig (done++[pr]) (reflectPart P nv orig st pr) := by
  obtain ⟨hF, hM, hU, hT, c, c0, cl, cm, cok⟩ := h
  obtain ⟨hok, hlen⟩ := reflect_mapOK P nv orig st pr hab ha hb
  rw [reflectPart_eq] at hok hlen ⊢
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some] at hok
  simp only at hlen ⊢
  generalize ((vertsOf orig pr.1).foldl
    (stepF (fun v => reflectPt (P pr.2.1) (sub2 (P pr.2.2) (P pr.2.1)) (P v)) nv)
    (st.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)]))=res at hok hlen ⊢
  have hfq : ∀ q, q<orig.length → ((List.range st.2.1.length).map (fun q =>
      if pr.1.contains q then mapTri res.2 (orig.getD q (0,0,0)) else st.2.1.getD q (0,0,0))).getD q (0,0,0)=
      if pr.1.contains q then mapTri res.2 (orig.getD q (0,0,0)) else st.2.1.getD q (0,0,0) :=
    fun q hq => getD_range_map _ _ q _ (by omega)
  have hd : ∀ j, j<done.length → (done++[pr]).getD j dflt=done.getD j dflt := fun j hj => getD_append_lt _ _ j _ hj
  have hm : ∀ j, j<done.length → (st.2.2++[res.2]).getD j []=st.2.2.getD j [] :=
    fun j hj => getD_append_lt _ _ j _ (by omega)
  have hdl : (done++[pr]).getD done.length dflt=pr := getD_append_eq _ _ _
  have hml : (st.2.2++[res.2]).getD done.length []=res.2 := by rw [← hM]; exact getD_append_eq _ _ _
  refine ⟨by simp [hF], by simp [hM], fun q hq hnot => ?_, fun j hj q hq hc => ?_, ?_⟩
  · have hpr : pr.1.contains q=false := by
      have := hnot done.length (by simp); rwa [hdl] at this
    rw [hfq q hq, hpr]
    exact hU q hq (fun j hj => by have := hnot j (by simp; omega); rwa [hd j hj] at this)
  · rw [hfq q hq]
    simp only [List.length_append, List.length_singleton] at hj
    rcases (show j<done.length ∨ j=done.length by omega) with hj'|rfl
    · rw [hd j hj'] at hc
      rw [hdis j hj' q hc, hm j hj']
      exact hT j hj' q hq hc
    · rw [hdl] at hc
      rw [hc, hml]; rfl
  · refine ⟨fun j => if j≤done.length then c j else res.1.length, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · simp only []; rw [ite_le_pos c _ _ 0 (by omega), c0]
    · simp only [List.length_append, List.length_singleton]; rw [ite_le_neg c _ _ _ (by omega)]
    · simp only [List.length_append, List.length_singleton] at hj
      simp only []
      rcases (show j<done.length ∨ j=done.length by omega) with hj'|rfl
      · rw [ite_le_pos c _ _ _ (by omega), ite_le_pos c _ _ _ (by omega)]; exact cm j hj'
      · rw [ite_le_pos c _ _ _ (Nat.le_refl _), ite_le_neg c _ _ _ (by omega), cl]; exact hlen
    · simp only [List.length_append, List.length_singleton] at hj
      simp only []
      rcases (show j<done.length ∨ j=done.length by omega) with hj'|rfl
      · rw [ite_le_pos c _ _ _ (by omega), ite_le_pos c _ _ _ (by omega), hd j hj', hm j hj']; exact cok j hj'
      · rw [ite_le_pos c _ _ _ (Nat.le_refl _), ite_le_neg c _ _ _ (by omega), cl, hdl, hml]; exact hok

/-- Pairwise disjoint parts. -/
def Disj (ps : List (List Nat × (Nat × Nat))) : Prop :=
  ∀ i j, i<ps.length → j<ps.length → ∀ q, (ps.getD i dflt).1.contains q=true →
    (ps.getD j dflt).1.contains q=true → i=j

theorem linv_fold (P : Nat → Q2) (nv : Nat) (orig : List Tri) (all : List (List Nat × (Nat × Nat)))
    (hD : Disj all) (hR : ∀ pr, pr∈all → pr.2.1≠pr.2.2 ∧ pr.2.1<nv ∧ pr.2.2<nv) :
    ∀ (ps done : List (List Nat × (Nat × Nat))) (st : LayoutState), done++ps=all → LInv nv orig done st →
      LInv nv orig all (ps.foldl (reflectPart P nv orig) st)
  | [], done, st, he, h => by simp only [List.append_nil] at he; subst he; exact h
  | pr::ps, done, st, he, h => by
    have hpr : pr∈all := by rw [← he]; simp
    have hstep := linv_step P nv orig done st pr h (fun j hj q hq => by
      cases hc : pr.1.contains q
      · rfl
      · exfalso
        have hl : done.length<all.length := by rw [← he]; simp
        have e1 : all.getD j dflt=done.getD j dflt := by rw [← he]; exact getD_append_lt _ _ j _ hj
        have e2 : all.getD done.length dflt=pr := by
          rw [← he, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]; simp
        have := hD j done.length (by omega) hl q (by rw [e1]; exact hq) (by rw [e2]; exact hc)
        omega) (hR pr hpr).1 (hR pr hpr).2.1 (hR pr hpr).2.2
    exact linv_fold P nv orig all hD hR ps (done++[pr]) _ (by rw [← he]; simp) hstep

/-! ### Facts on the source-free mesh -/

theorem extFaces0_lt : extFaces0.all (fun t => decide (t.1<901) && decide (t.2.1<901) && decide (t.2.2<901))=true := by
  decide +kernel

theorem extEdges_lt : extEdgesLit.all (fun p => decide (p.1<p.2))=true := by decide +kernel

theorem extFaces_getD (N q : Nat) (hq : q<1797) : (extFaces N).getD q (0,0,0)=mapLabels (sh N) (F0 q) := by
  have h0 := lengths_ok.2.2.1
  simp only [extFaces, List.getD_eq_getElem?_getD, List.getElem?_map, F0,
    List.getElem?_eq_getElem (show q<extFaces0.length by omega), Option.map_some, Option.getD_some]

theorem extFaces_length (N : Nat) : (extFaces N).length=1797 := by
  simp [extFaces, lengths_ok.2.2.1]

theorem orig_lt (N q : Nat) (hq : q<1797) (v : Nat) (hv : v∈triList ((extFaces N).getD q (0,0,0))) : v<901+N := by
  have h := List.all_eq_true.mp extFaces0_lt (F0 q) (by
    unfold F0; exact getD_mem _ _ _ (by rw [lengths_ok.2.2.1]; exact hq))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [extFaces_getD N q hq] at hv
  simp only [triList, mapLabels, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with rfl|rfl|rfl <;> (apply sh_cases N _ (fun z => z<901+N) <;> intro <;> omega)

theorem E0_lt (x : Nat) (hx : x<2697) : (E0 x).1<(E0 x).2 := by
  have := List.all_eq_true.mp extEdges_lt (E0 x) (by
    rw [E0_eq]; exact getD_mem _ _ _ (by rw [lengths_ok.1]; exact hx))
  simpa using this

/-- The (shifted) label of exterior edge `x`. -/
abbrev lab (N x : Nat) : Nat × Nat := shiftPair N (E0 x)

theorem lab_lt (N x : Nat) (hx : x<2697) : (lab N x).1<(lab N x).2 := by
  have := E0_lt x hx
  show sh N _<sh N _
  rw [sh_eq_ite, sh_eq_ite]; split <;> split <;> omega

/-- Exact incidence of a non-port label in the source-free faces with `N` sources. -/
theorem orig_hasEdge (N x : Nat) (hx : x<2697) (hnp : isPortB (E0 x)=false) (q : Nat) (hq : q<1797) :
    hasEdge ((extFaces N).getD q (0,0,0)) (lab N x)=true ↔ q=(I0 x).1 ∨ q=(I0 x).2 := by
  rw [extFaces_getD N q hq, hasEdge_shift]
  have h := incid0_exact x hx
  rw [hnp] at h
  simp only [Bool.false_eq_true, ite_false] at h
  have hm := mem_incid0 (E0 x) q
  rw [h] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  constructor
  · intro he; exact hm.mpr ⟨hq, he⟩
  · intro he; exact (hm.mp he).2

theorem lab_edge (N x : Nat) (hx : x<2697) (hnp : isPortB (E0 x)=false) :
    lab N x=edgeOf (lab N x).1 (lab N x).2 ∧ (lab N x).1∈triList ((extFaces N).getD (I0 x).1 (0,0,0)) ∧
      (lab N x).2∈triList ((extFaces N).getD (I0 x).1 (0,0,0)) ∧
      (lab N x).1∈triList ((extFaces N).getD (I0 x).2 (0,0,0)) ∧
      (lab N x).2∈triList ((extFaces N).getD (I0 x).2 (0,0,0)) := by
  obtain ⟨h1, _, hr⟩ := inc_spec x hx
  have h2 : (I0 x).2<1797 := by
    rcases hr with ⟨h, _⟩|⟨_, _, h, _⟩
    · rw [hnp] at h; cases h
    · exact h
  have hlt := lab_lt N x hx
  have he : lab N x=edgeOf (lab N x).1 (lab N x).2 := by
    unfold edgeOf; rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
  have e1 := (orig_hasEdge N x hx hnp _ h1).mpr (Or.inl rfl)
  have e2 := (orig_hasEdge N x hx hnp _ h2).mpr (Or.inr rfl)
  rw [he] at e1 e2
  exact ⟨he, (hasEdge_ends _ _ _ e1).1, (hasEdge_ends _ _ _ e1).2, (hasEdge_ends _ _ _ e2).1,
    (hasEdge_ends _ _ _ e2).2⟩

/-- Same incidences position by position give the same incidence list. -/
theorem incidFrom_congr (e e' : Nat × Nat) : ∀ (k : Nat) (fs gs : List Tri), fs.length=gs.length →
    (∀ q, q<fs.length → hasEdge (fs.getD q (0,0,0)) e=hasEdge (gs.getD q (0,0,0)) e') →
    incidFrom e k fs=incidFrom e' k gs
  | _, [], [], _, _ => rfl
  | _, [], _::_, h, _ => by simp at h
  | _, _::_, [], h, _ => by simp at h
  | k, f::fs, g::gs, hl, h => by
    simp only [incidFrom]
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    rw [h0, incidFrom_congr e e' (k+1) fs gs (by simpa using hl) (fun q hq => by
      have := h (q+1) (by simp; omega); simpa using this)]

/-! ### Rims -/

theorem partRim_spec (N : Nat) (part : List Nat) :
    ∃ k, k<6 ∧ partRim N part=rimEdge k ∧
      ((∃ a, a<6 ∧ part.contains (lowerRim N a)=true) → part.contains (lowerRim N k)=true) := by
  unfold partRim
  cases h : (List.range 6).find? (fun a => part.contains (lowerRim N a)) with
  | none =>
    refine ⟨0, by omega, rfl, fun ⟨a, ha, hc⟩ => ?_⟩
    have := List.find?_eq_none.mp h a (List.mem_range.mpr ha)
    rw [hc] at this; exact absurd this (by decide)
  | some k =>
    exact ⟨k, List.mem_range.mp (List.mem_of_find?_eq_some h), rfl, fun _ => by
      have := List.find?_some (p := fun a => part.contains (lowerRim N a)) h; simpa using this⟩

theorem rimEdge_spec (k : Nat) (hk : k<6) : 3≤(rimEdge k).1 ∧ (rimEdge k).1<(rimEdge k).2 ∧ (rimEdge k).2<9 := by
  unfold rimEdge edgeOf; simp only; omega

theorem rimEdge_inj (k k' : Nat) (hk : k<6) (hk' : k'<6) (h : rimEdge k=rimEdge k') : k=k' := by
  unfold rimEdge edgeOf at h; simp only [Prod.mk.injEq] at h; omega

/-- A label inside the rim pair of a part is that rim. -/
theorem rim_of_sub (N x : Nat) (hx : x<2697) (k : Nat) (hk : k<6)
    (h1 : (lab N x).1=(rimEdge k).1 ∨ (lab N x).1=(rimEdge k).2)
    (h2 : (lab N x).2=(rimEdge k).1 ∨ (lab N x).2=(rimEdge k).2) : E0 x=rimEdge k := by
  have hlt := lab_lt N x hx
  have hr := rimEdge_spec k hk
  have e1 : (lab N x).1=(rimEdge k).1 := by omega
  have e2 : (lab N x).2=(rimEdge k).2 := by omega
  have f1 := (sh_eq_small (N:=N) (x:=(E0 x).1) (show (rimEdge k).1<285 by omega)).mp e1
  have f2 := (sh_eq_small (N:=N) (x:=(E0 x).2) (show (rimEdge k).2<285 by omega)).mp e2
  exact Prod.ext f1 f2

theorem isRim_of (x k : Nat) (hk : k<6) (h : E0 x=rimEdge k) : isRimB (E0 x)=true := by
  unfold isRimB; rw [h]; exact List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, by simp⟩

/-! ### The lower parts -/

theorem zip_map_self {α β : Type} (f : α → β) : ∀ l : List α, l.zip (l.map f)=l.map (fun p => (p, f p))
  | [] => rfl
  | a::l => by simp [zip_map_self f l]

theorem groups_getD (Vl rep : List Nat) (i : Nat) (hi : i<(ufGroups Vl rep).length) :
    (ufGroups Vl rep).getD i []=Vl.filter (fun g => ufFind rep g==ufFind rep ((minima (ufFind rep) Vl).getD i 0)) := by
  unfold ufGroups at hi ⊢
  simp only [List.length_map] at hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem partIdx_of_mem (Vl rep : List Nat) (hnd : Vl.Nodup) (i : Nat) (hi : i<(ufGroups Vl rep).length) (q : Nat)
    (hq : q∈(ufGroups Vl rep).getD i []) : partIdx (ufGroups Vl rep) q=i := by
  rw [groups_getD Vl rep i hi] at hq
  have hi' : i<(minima (ufFind rep) Vl).length := by unfold ufGroups at hi; simpa using hi
  obtain ⟨hqV, he⟩ := List.mem_filter.mp hq
  rw [partIdx_eq_idx Vl rep hnd q hqV i hi']
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using he

theorem mem_partIdx (Vl rep : List Nat) (hnd : Vl.Nodup) (q : Nat) (hq : q∈Vl) :
    partIdx (ufGroups Vl rep) q<(ufGroups Vl rep).length ∧ q∈(ufGroups Vl rep).getD (partIdx (ufGroups Vl rep) q) [] := by
  obtain ⟨m, hm, hmq⟩ := minima_mem (ufFind rep) Vl q hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have hl : i<(ufGroups Vl rep).length := by unfold ufGroups; simpa using hi
  have hmem : q∈(ufGroups Vl rep).getD i [] := by
    rw [groups_getD Vl rep i hl]
    apply List.mem_filter.mpr
    refine ⟨hq, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hmq]
  rw [partIdx_of_mem Vl rep hnd i hl q hmem]
  exact ⟨hl, hmem⟩

theorem lowerList_nodup : lowerList.Nodup := (List.nodup_range).filter _

theorem mem_lowerList (q : Nat) : q∈lowerList ↔ 561≤q ∧ q<1797 := by
  simp [lowerList, lowerV]

/-! ### Properties of one vertex map -/

section MapFacts
variable {orig : List Tri} {part : List Nat} {a b lo hi : Nat} {m : List (Nat × Nat)}

theorem mem_vertsOf_iff (v : Nat) : v∈vertsOf orig part ↔ ∃ q, q∈part ∧ v∈triList (orig.getD q (0,0,0)) := by
  unfold vertsOf; rw [List.mem_eraseDups, List.mem_mergeSort, List.mem_flatMap]

theorem mapOK_some (h : MapOK orig part a b lo hi m) (v : Nat) (hv : v∈vertsOf orig part) :
    m.lookup v=some (mpf m v) := by
  obtain ⟨q, hq, hvq⟩ := (mem_vertsOf_iff v).mp hv
  have hs := h.1 q hq v hvq
  unfold mpf
  cases hl : m.lookup v with
  | none => rw [hl] at hs; cases hs
  | some w => rfl

theorem mapOK_val (h : MapOK orig part a b lo hi m) (v : Nat) (hv : v∈vertsOf orig part) :
    (mpf m v=v ∧ (v=a ∨ v=b)) ∨ (v≠a ∧ v≠b ∧ lo≤mpf m v ∧ mpf m v<hi) := by
  rcases h.2.1 v _ (mapOK_some h v hv) with ⟨h1, h2⟩|⟨h1, h2⟩|h3
  · exact Or.inl ⟨by rw [h2, h1], Or.inl h1⟩
  · exact Or.inl ⟨by rw [h2, h1], Or.inr h1⟩
  · exact Or.inr h3

theorem mapOK_inj (h : MapOK orig part a b lo hi m) :
    ∀ x, x∈vertsOf orig part → ∀ y, y∈vertsOf orig part → mpf m x=mpf m y → x=y := by
  intro x hx y hy he
  have h1 := mapOK_some h x hx
  have h2 := mapOK_some h y hy
  rw [he] at h1
  exact h.2.2 x y _ h1 h2

theorem mapTri_mem (t : Tri) (z : Nat) (hz : z∈triList (mapTri m t)) : ∃ y, y∈triList t ∧ z=mpf m y := by
  rw [mapTri_eq] at hz
  simp only [triList, List.mem_cons, List.mem_nil_iff, or_false] at hz ⊢
  rcases hz with rfl|rfl|rfl
  · exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩

/-- A vertex of a mapped face is a rim end or lies in the fresh block of the map. -/
theorem mapped_vertex (h : MapOK orig part a b lo hi m) (q : Nat) (hq : q∈part) (z : Nat)
    (hz : z∈triList (mapTri m (orig.getD q (0,0,0)))) : z=a ∨ z=b ∨ (lo≤z ∧ z<hi) := by
  obtain ⟨y, hy, rfl⟩ := mapTri_mem _ z hz
  rcases mapOK_val h y ((mem_vertsOf_iff y).mpr ⟨q, hq, hy⟩) with ⟨e1, e2|e2⟩|⟨_, _, e3, e4⟩
  · exact Or.inl (by rw [e1, e2])
  · exact Or.inr (Or.inl (by rw [e1, e2]))
  · exact Or.inr (Or.inr ⟨e3, e4⟩)

theorem hasEdge_mapped (h : MapOK orig part a b lo hi m) (q : Nat) (hq : q∈part) (u v : Nat)
    (hu : u∈vertsOf orig part) (hv : v∈vertsOf orig part) :
    hasEdge (mapTri m (orig.getD q (0,0,0))) (edgeOf (mpf m u) (mpf m v))=hasEdge (orig.getD q (0,0,0)) (edgeOf u v) := by
  rw [mapTri_eq]
  exact hasEdge_map (mpf m) (vertsOf orig part) (mapOK_inj h) _
    (fun y hy => (mem_vertsOf_iff y).mpr ⟨q, hq, hy⟩) u v hu hv

end MapFacts

theorem c_mono (c : Nat → Nat) (n : Nat) (cm : ∀ j, j<n → c j≤c (j+1)) :
    ∀ i j, i≤j → j≤n → c i≤c j := by
  intro i j hij hjn
  induction j with
  | zero => have : i=0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    rcases (show i≤j ∨ i=j+1 by omega) with h|h
    · exact Nat.le_trans (ih h (by omega)) (cm j (by omega))
    · subst h; exact Nat.le_refl _

/-! ### The layout of a decoded state -/

theorem getD_map_pair (f : List Nat → Nat × Nat) (parts : List (List Nat)) (j : Nat) (hj : j<parts.length) :
    (parts.map (fun p => (p, f p))).getD j dflt=(parts.getD j [], f (parts.getD j [])) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem lowerParts_eq (N : Nat) (e : List Bool) (parts : List (List Nat))
    (hparts : ufTreeParts 1797 lowerList (selEdges N e lowerV)=some parts) : lowerParts N e=parts := by
  unfold lowerParts; rw [hparts]; rfl

theorem parts_groups (N : Nat) (e : List Bool) (parts : List (List Nat))
    (hparts : ufTreeParts 1797 lowerList (selEdges N e lowerV)=some parts) :
    ∃ rep, ufRun (List.range 1797) (selEdges N e lowerV)=some rep ∧ parts=ufGroups lowerList rep := by
  unfold ufTreeParts at hparts
  obtain ⟨rep, h1, h2⟩ := Option.map_eq_some_iff.mp hparts
  exact ⟨rep, h1, h2.symm⟩

/-- **Layout invariant** for the decoded state (lower `tree_parts` successful). -/
theorem layout_linv (P : Nat → Q2) (N : Nat) (e : List Bool) (parts : List (List Nat))
    (hparts : ufTreeParts 1797 lowerList (selEdges N e lowerV)=some parts) :
    LInv (901+N) (extFaces N) (parts.map (fun p => (p, partRim N p))) (layoutOf P N e) := by
  obtain ⟨rep, _, hpg⟩ := parts_groups N e parts hparts
  rw [show layoutOf P N e=((lowerParts N e).zip ((lowerParts N e).map (partRim N))).foldl
    (reflectPart P (901+N) (extFaces N)) ([], extFaces N, []) from rfl]
  rw [lowerParts_eq N e parts hparts, zip_map_self]
  apply linv_fold P (901+N) (extFaces N) (parts.map (fun p => (p, partRim N p))) ?_ ?_
    (parts.map (fun p => (p, partRim N p))) [] _ rfl (linv_init _ _)
  · intro i j hi hj q h1 h2
    have hi' : i<parts.length := by simpa using hi
    have hj' : j<parts.length := by simpa using hj
    rw [getD_map_pair _ _ i hi'] at h1
    rw [getD_map_pair _ _ j hj'] at h2
    simp only [List.contains_iff_mem] at h1 h2
    rw [hpg] at h1 h2 hi' hj'
    rw [← partIdx_of_mem lowerList rep lowerList_nodup i hi' q h1, partIdx_of_mem lowerList rep lowerList_nodup j hj' q h2]
  · intro pr hpr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hpr
    obtain ⟨k, hk, hr, _⟩ := partRim_spec N p
    have := rimEdge_spec k hk
    simp only [hr]; omega

/-! ### The hinge label used by `selectedHinges` -/

/-- The label `selectedHinges` attaches to the retained label `x` (reflected for lower hinges). -/
def hingeLab (N : Nat) (e : List Bool) (L : LayoutState) (x : Nat) : Nat × Nat :=
  if 561≤(I0 x).1 ∧ 561≤(I0 x).2 then
    edgeOf (mpf (L.2.2.getD (partIdx (lowerParts N e) (I0 x).1) []) (lab N x).1)
      (mpf (L.2.2.getD (partIdx (lowerParts N e) (I0 x).1) []) (lab N x).2)
  else lab N x

theorem selectedHinges_eq (N : Nat) (e : List Bool) (L : LayoutState) :
    selectedHinges N e L=(((List.range 2697).filter (fun x => bit e x && !isPortB (E0 x))).map
      (fun x => ((I0 x).1, (I0 x).2, hingeLab N e L x))).mergeSort (fun p q => lexLe p.2.2 q.2.2) := by
  unfold selectedHinges
  refine congrArg (fun l => List.mergeSort l _) ?_
  apply List.map_congr_left
  intro x _
  unfold hingeLab
  by_cases h : 561≤(I0 x).1 ∧ 561≤(I0 x).2
  · simp only [h]; rfl
  · simp only [h, ite_false]

/-! ### The incidence of the hinge labels in the layout -/

theorem isPortIdx_of_nonport (N x : Nat) (hnp : isPortB (E0 x)=false) : isPortIdx N x=false := by
  cases h : isPortIdx N x
  · rfl
  · exfalso
    unfold isPortIdx at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h|h)|h <;>
      (rw [h, port_eq N _ (by decide), (E0_port _ (by decide)).1] at hnp; exact absurd hnp (by decide))

theorem lowerRim_of (N x k : Nat) (hx : x<2697) (hnp : isPortB (E0 x)=false) (hk : E0 x=rimEdge k) :
    lowerRim N k=(I0 x).2 := by
  have hidx : extEdgesLit.idxOf (E0 x)=x := by
    have h := List.Nodup.idxOf_getElem extEdgesLit_nodup x (by rw [lengths_ok.1]; exact hx)
    rw [← getD_lt (0,0) (by rw [lengths_ok.1]; exact hx)] at h
    rw [E0_eq]; exact h
  unfold lowerRim rimIdx extEdges
  rw [idxOf_map_inj (shiftPair N) (fun _ _ h => shiftPair_eq.mp h), ← hk, hidx, locEnds_nonport N x hx hnp]

theorem lab_rim (N k : Nat) (hk : k<6) : shiftPair N (rimEdge k)=rimEdge k := by
  have := rimEdge_spec k hk
  unfold shiftPair
  rw [sh_small (by omega), sh_small (by omega)]

/-- **The layout incidence of every retained non-port hinge label is the local face pair.**
`hD6` (decode test D6: each lower tree carries exactly one rim) is used only for rim hinges. -/
theorem layout_incid (P : Nat → Q2) (N : Nat) (e : List Bool) (parts : List (List Nat))
    (hparts : ufTreeParts 1797 lowerList (selEdges N e lowerV)=some parts)
    (x : Nat) (hx : x<2697) (hb : bit e x=true) (hnp : isPortB (E0 x)=false)
    (hD6 : (I0 x).1<561 → 561≤(I0 x).2 → ∀ part, part∈parts →
      ∃ a, a<6 ∧ lowerRim N a∈part ∧ ∀ a', a'<6 → lowerRim N a'∈part → a'=a) :
    incid (layoutOf P N e).2.1 (hingeLab N e (layoutOf P N e) x)=[(I0 x).1, (I0 x).2] := by
  obtain ⟨hF, _, hU, hT, c, _, _, cm, cok⟩ := layout_linv P N e parts hparts
  obtain ⟨rep, hrun, hpg⟩ := parts_groups N e parts hparts
  generalize hLdef : layoutOf P N e=L at hF hU hT cok ⊢
  have hlen : (parts.map (fun p => (p, partRim N p))).length=parts.length := by simp
  have U : ∀ q, q<1797 → (∀ j, j<parts.length → (parts.getD j []).contains q=false) →
      L.2.1.getD q (0,0,0)=(extFaces N).getD q (0,0,0) := fun q hq h =>
    hU q (by rw [extFaces_length]; exact hq) (fun j hj => by
      rw [hlen] at hj; rw [getD_map_pair _ _ j hj]; exact h j hj)
  have T : ∀ j, j<parts.length → ∀ q, q<1797 → (parts.getD j []).contains q=true →
      L.2.1.getD q (0,0,0)=mapTri (L.2.2.getD j []) ((extFaces N).getD q (0,0,0)) := fun j hj q hq h =>
    hT j (by rw [hlen]; exact hj) q (by rw [extFaces_length]; exact hq) (by rw [getD_map_pair _ _ j hj]; exact h)
  have OK : ∀ j, j<parts.length → MapOK (extFaces N) (parts.getD j []) (partRim N (parts.getD j [])).1
      (partRim N (parts.getD j [])).2 (901+N+c j) (901+N+c (j+1)) (L.2.2.getD j []) := fun j hj => by
    have := cok j (by rw [hlen]; exact hj); rw [getD_map_pair _ _ j hj] at this; exact this
  have CM := c_mono c parts.length (fun j hj => cm j (by rw [hlen]; exact hj))
  -- the partition
  have pidx : ∀ j, j<parts.length → ∀ q, (parts.getD j []).contains q=true → partIdx parts q=j := by
    intro j hj q hq; rw [hpg] at hj hq ⊢
    exact partIdx_of_mem lowerList rep lowerList_nodup j hj q (List.contains_iff_mem.mp hq)
  have pmem : ∀ q, q∈lowerList → partIdx parts q<parts.length ∧ (parts.getD (partIdx parts q) []).contains q=true := by
    intro q hq; rw [hpg]
    obtain ⟨h1, h2⟩ := mem_partIdx lowerList rep lowerList_nodup q hq
    exact ⟨h1, List.contains_iff_mem.mpr h2⟩
  have plow : ∀ j, j<parts.length → ∀ q, (parts.getD j []).contains q=true → 561≤q := by
    intro j hj q hq; rw [hpg] at hj hq
    rw [groups_getD lowerList rep j hj] at hq
    exact ((mem_lowerList q).mp (List.mem_filter.mp (List.contains_iff_mem.mp hq)).1).1
  have one : ∀ q, q<1797 → (∃ j, j<parts.length ∧ (parts.getD j []).contains q=true) ∨
      (∀ j, j<parts.length → (parts.getD j []).contains q=false) := by
    intro q _
    by_cases h : ∃ j, j<parts.length ∧ (parts.getD j []).contains q=true
    · exact Or.inl h
    · refine Or.inr (fun j hj => ?_)
      cases hc : (parts.getD j []).contains q
      · rfl
      · exact absurd ⟨j, hj, hc⟩ h
  -- the label and its faces
  obtain ⟨hle, hu1, hv1, hu2, hv2⟩ := lab_edge N x hx hnp
  obtain ⟨hf, _, hr⟩ := inc_spec x hx
  obtain ⟨hfg, hg, hrim, hnrim⟩ : (I0 x).1<(I0 x).2 ∧ (I0 x).2<1797 ∧
      (isRimB (E0 x)=true → (I0 x).1<561 ∧ 561≤(I0 x).2) ∧ (isRimB (E0 x)=false → (I0 x).2<561 ∨ 561≤(I0 x).1) := by
    rcases hr with ⟨h, _⟩|⟨_, h1, h2, _, h3, h4⟩
    · rw [hnp] at h; cases h
    · exact ⟨h1, h2, h3, h4⟩
  have hlt1 : (lab N x).1<901+N := orig_lt N _ hf _ hu1
  have hlt2 : (lab N x).2<901+N := orig_lt N _ hf _ hv1
  have ohit := orig_hasEdge N x hx hnp
  -- a mapped face carrying the unmapped label forces a rim
  have rim_hit : ∀ j, j<parts.length → ∀ q, q<1797 → (parts.getD j []).contains q=true →
      hasEdge (mapTri (L.2.2.getD j []) ((extFaces N).getD q (0,0,0))) (lab N x)=true →
      ∃ k, k<6 ∧ partRim N (parts.getD j [])=rimEdge k ∧ E0 x=rimEdge k := by
    intro j hj q _ hc h
    rw [hle] at h
    obtain ⟨a1, a2⟩ := hasEdge_ends _ _ _ h
    obtain ⟨k, hk, hrk, _⟩ := partRim_spec N (parts.getD j [])
    have hqm := List.contains_iff_mem.mp hc
    have m1 := mapped_vertex (OK j hj) q hqm _ a1
    have m2 := mapped_vertex (OK j hj) q hqm _ a2
    rw [hrk] at m1 m2
    refine ⟨k, hk, hrk, rim_of_sub N x hx k hk ?_ ?_⟩
    · rcases m1 with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · omega
    · rcases m2 with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · omega
  -- reduce to a pointwise comparison with the source-free faces
  have horig : incid (extFaces N) (lab N x)=[(I0 x).1, (I0 x).2] := by
    have h := incid0_exact x hx
    rw [hnp] at h
    simp only [Bool.false_eq_true, ite_false] at h
    rw [← h]
    exact incidFrom_shift N (E0 x) 0 extFaces0
  rw [← horig]
  apply incidFrom_congr _ _ 0 _ _ (by rw [hF])
  intro q hq
  rw [hF, extFaces_length] at hq
  have hlp := lowerParts_eq N e parts hparts
  by_cases hll : 561≤(I0 x).1 ∧ 561≤(I0 x).2
  · -- both faces lower: the label is reflected
    have hfL : (I0 x).1∈lowerList := (mem_lowerList _).mpr ⟨hll.1, hf⟩
    have hgL : (I0 x).2∈lowerList := (mem_lowerList _).mpr ⟨hll.2, hg⟩
    obtain ⟨hj, hfj⟩ := pmem _ hfL
    have hsame : partIdx parts (I0 x).2=partIdx parts (I0 x).1 := by
      have hes : ∀ p, p∈selEdges N e lowerV → p.1<1797 ∧ p.2<1797 := by
        intro p hp
        obtain ⟨x', _, _, _, _, rfl, h1, h2⟩ := sel_nonport N e lowerV p hp
        simp only [lowerV, Bool.and_eq_true, decide_eq_true_eq] at h1 h2; omega
      have hmem := sel_of N e lowerV x hx hb hnp (isPortIdx_of_nonport N x hnp)
        (by simp only [lowerV, Bool.and_eq_true, decide_eq_true_eq]; omega)
        (by simp only [lowerV, Bool.and_eq_true, decide_eq_true_eq]; omega)
      have hf' := ((uf_some_inv 1797 _ hes rep hrun).2 _ _ hf hg).mpr
        (ConvexUnfolding.SectionG.ReachTools.reach_single (Or.inl hmem))
      rw [hpg]
      exact ((partIdx_eq_iff lowerList rep _ _ hgL hfL).mpr hf'.symm)
    generalize hjd : partIdx parts (I0 x).1=j at hj hfj hsame
    have hgj := (pmem _ hgL).2
    rw [hsame] at hgj
    have hlab : hingeLab N e L x=edgeOf (mpf (L.2.2.getD j []) (lab N x).1) (mpf (L.2.2.getD j []) (lab N x).2) := by
      unfold hingeLab; rw [hlp, hjd]; simp only [hll, and_self, ite_true]
    rw [hlab]
    have huV := mem_vertsOf (extFaces N) _ _ (List.contains_iff_mem.mp hfj) _ hu1
    have hvV := mem_vertsOf (extFaces N) _ _ (List.contains_iff_mem.mp hfj) _ hv1
    -- one end of the label is a fresh vertex of block `j`
    obtain ⟨w, hw, hw1, hw2⟩ : ∃ w, (w=(lab N x).1 ∨ w=(lab N x).2) ∧
        901+N+c j≤mpf (L.2.2.getD j []) w ∧ mpf (L.2.2.getD j []) w<901+N+c (j+1) := by
      obtain ⟨k, hk, hrk, _⟩ := partRim_spec N (parts.getD j [])
      rcases mapOK_val (OK j hj) _ huV with ⟨_, hu⟩|⟨_, _, h3, h4⟩
      · rcases mapOK_val (OK j hj) _ hvV with ⟨_, hv⟩|⟨_, _, h3, h4⟩
        · rw [hrk] at hu hv
          have := hrim (isRim_of x k hk (rim_of_sub N x hx k hk hu hv)); omega
        · exact ⟨_, Or.inr rfl, h3, h4⟩
      · exact ⟨_, Or.inl rfl, h3, h4⟩
    have hwE : mpf (L.2.2.getD j []) w∈triList (L.2.1.getD q (0,0,0)) ∨
        hasEdge (L.2.1.getD q (0,0,0)) (edgeOf (mpf (L.2.2.getD j []) (lab N x).1) (mpf (L.2.2.getD j []) (lab N x).2))=false := by
      cases hh : hasEdge (L.2.1.getD q (0,0,0)) (edgeOf (mpf (L.2.2.getD j []) (lab N x).1) (mpf (L.2.2.getD j []) (lab N x).2))
      · exact Or.inr rfl
      · obtain ⟨a1, a2⟩ := hasEdge_ends _ _ _ hh
        rcases hw with rfl|rfl
        · exact Or.inl a1
        · exact Or.inl a2
    rcases one q hq with ⟨j', hj', hc⟩|hnone
    · by_cases hjj : j'=j
      · subst hjj
        rw [T j' hj' q hq hc, hasEdge_mapped (OK j' hj') q (List.contains_iff_mem.mp hc) _ _ huV hvV, ← hle]
      · have hR : hasEdge ((extFaces N).getD q (0,0,0)) (lab N x)=false := by
          cases hh : hasEdge ((extFaces N).getD q (0,0,0)) (lab N x)
          · rfl
          · exfalso
            rcases (ohit q hq).mp hh with rfl|rfl
            · exact hjj ((pidx j' hj' _ hc).symm.trans hjd)
            · exact hjj ((pidx j' hj' _ hc).symm.trans ((pidx j hj _ hgj)))
        rw [hR]
        rcases hwE with hm|hm
        · exfalso
          rw [T j' hj' q hq hc] at hm
          obtain ⟨k', hk', hrk', _⟩ := partRim_spec N (parts.getD j' [])
          have := rimEdge_spec k' hk'
          rcases mapped_vertex (OK j' hj') q (List.contains_iff_mem.mp hc) _ hm with h|h|⟨h1, h2⟩
          · rw [hrk'] at h; omega
          · rw [hrk'] at h; omega
          · rcases Nat.lt_or_gt_of_ne hjj with hlt|hlt
            · have := CM (j'+1) j (by omega) (by omega); omega
            · have := CM (j+1) j' (by omega) (by omega); omega
        · exact hm
    · rw [U q hq hnone]
      have hR : hasEdge ((extFaces N).getD q (0,0,0)) (lab N x)=false := by
        cases hh : hasEdge ((extFaces N).getD q (0,0,0)) (lab N x)
        · rfl
        · exfalso
          rcases (ohit q hq).mp hh with rfl|rfl
          · rw [hnone j hj] at hfj; cases hfj
          · rw [hnone j hj] at hgj; cases hgj
      rw [hR]
      rcases hwE with hm|hm
      · exfalso; rw [U q hq hnone] at hm; have := orig_lt N q hq _ hm; omega
      · rw [U q hq hnone] at hm; exact hm
  · have hlab : hingeLab N e L x=lab N x := by unfold hingeLab; simp only [hll, ite_false]
    rw [hlab]
    cases hrx : isRimB (E0 x)
    · -- both faces upper
      have hup : (I0 x).2<561 := by
        rcases hnrim hrx with h|h
        · exact h
        · exact absurd ⟨h, by omega⟩ hll
      rcases one q hq with ⟨j', hj', hc⟩|hnone
      · rw [T j' hj' q hq hc]
        have hR : hasEdge ((extFaces N).getD q (0,0,0)) (lab N x)=false := by
          cases hh : hasEdge ((extFaces N).getD q (0,0,0)) (lab N x)
          · rfl
          · exfalso; have := plow j' hj' q hc; rcases (ohit q hq).mp hh with rfl|rfl <;> omega
        rw [hR]
        cases hh : hasEdge (mapTri (L.2.2.getD j' []) ((extFaces N).getD q (0,0,0))) (lab N x)
        · rfl
        · exfalso
          obtain ⟨k, hk, _, hk2⟩ := rim_hit j' hj' q hq hc hh
          rw [isRim_of x k hk hk2] at hrx; cases hrx
      · rw [U q hq hnone]
    · -- a rim hinge
      obtain ⟨hlow, hhigh⟩ := hrim hrx
      obtain ⟨k0, hk0, hk0e⟩ : ∃ k, k<6 ∧ E0 x=rimEdge k := by
        unfold isRimB at hrx
        obtain ⟨k, hk, he⟩ := List.any_eq_true.mp hrx
        exact ⟨k, List.mem_range.mp hk, by simpa using he⟩
      have hgL : (I0 x).2∈lowerList := (mem_lowerList _).mpr ⟨hhigh, hg⟩
      obtain ⟨hj, hgj⟩ := pmem _ hgL
      generalize hjd : partIdx parts (I0 x).2=j at hj hgj
      have hlr := lowerRim_of N x k0 hx hnp hk0e
      have hpart : partRim N (parts.getD j [])=rimEdge k0 := by
        obtain ⟨a, _, _, huniq⟩ := hD6 hlow hhigh _ (getD_mem _ _ _ hj)
        obtain ⟨k, hk, hrk, hcond⟩ := partRim_spec N (parts.getD j [])
        have h1 := hcond ⟨k0, hk0, by rw [hlr]; exact hgj⟩
        have e1 := huniq k hk (List.contains_iff_mem.mp h1)
        have e2 := huniq k0 hk0 (by rw [hlr]; exact List.contains_iff_mem.mp hgj)
        rw [hrk, e1, ← e2]
      have hlabr : lab N x=rimEdge k0 := by
        show shiftPair N (E0 x)=_; rw [hk0e, lab_rim N k0 hk0]
      have huV := mem_vertsOf (extFaces N) _ _ (List.contains_iff_mem.mp hgj) _ hu2
      have hvV := mem_vertsOf (extFaces N) _ _ (List.contains_iff_mem.mp hgj) _ hv2
      have hfix : ∀ y, y∈vertsOf (extFaces N) (parts.getD j []) → (y=(lab N x).1 ∨ y=(lab N x).2) →
          mpf (L.2.2.getD j []) y=y := by
        intro y hy hy'
        rcases mapOK_val (OK j hj) y hy with ⟨h1, _⟩|⟨h1, h2, _, _⟩
        · exact h1
        · exfalso
          rw [hpart, ← hlabr] at h1 h2
          rcases hy' with h|h
          · exact h1 h
          · exact h2 h
      rcases one q hq with ⟨j', hj', hc⟩|hnone
      · by_cases hjj : j'=j
        · subst hjj
          rw [T j' hj' q hq hc]
          have := hasEdge_mapped (OK j' hj') q (List.contains_iff_mem.mp hc) _ _ huV hvV
          rw [hfix _ huV (Or.inl rfl), hfix _ hvV (Or.inr rfl), ← hle] at this
          exact this
        · have hR : hasEdge ((extFaces N).getD q (0,0,0)) (lab N x)=false := by
            cases hh : hasEdge ((extFaces N).getD q (0,0,0)) (lab N x)
            · rfl
            · exfalso
              rcases (ohit q hq).mp hh with rfl|rfl
              · have := plow j' hj' _ hc; omega
              · exact hjj ((pidx j' hj' _ hc).symm.trans hjd)
          rw [T j' hj' q hq hc, hR]
          cases hh : hasEdge (mapTri (L.2.2.getD j' []) ((extFaces N).getD q (0,0,0))) (lab N x)
          · rfl
          · exfalso
            obtain ⟨k', hk', hrk', hk2⟩ := rim_hit j' hj' q hq hc hh
            have hkk : k'=k0 := rimEdge_inj k' k0 hk' hk0 (hk2.symm.trans hk0e)
            obtain ⟨a', ha', hm', _⟩ := hD6 hlow hhigh _ (getD_mem _ _ _ hj')
            obtain ⟨k'', hk'', hrk'', hcond⟩ := partRim_spec N (parts.getD j' [])
            have hc' := hcond ⟨a', ha', List.contains_iff_mem.mpr hm'⟩
            have hkk' : k''=k' := rimEdge_inj _ _ hk'' hk' (hrk''.symm.trans hrk')
            rw [hkk', hkk, hlr] at hc'
            exact hjj ((pidx j' hj' _ hc').symm.trans hjd)
      · rw [U q hq hnone]

/-- Python `LightCap.E` entry of a label of the layout: `(fs[0], fs[1], e)` when the label has
exactly two faces in `incidence(self.faces)` (otherwise `edge_index[e]` raises). -/
def pyHinge (L : LayoutState) (l : Nat × Nat) : Option (Nat × Nat × (Nat × Nat)) :=
  match incid L.2.1 l with
  | [f, g] => some (f, g, l)
  | _ => none

/-- **Hinge source**: Python's `cap.E[edge_index[e]]` for the reflected label `e` of a retained
non-port label `x` is exactly the hinge `((I0 x).1, (I0 x).2, e)` used by `selectedHinges`. -/
theorem pyHinge_eq (P : Nat → Q2) (N : Nat) (e : List Bool) (parts : List (List Nat))
    (hparts : ufTreeParts 1797 lowerList (selEdges N e lowerV)=some parts)
    (x : Nat) (hx : x<2697) (hb : bit e x=true) (hnp : isPortB (E0 x)=false)
    (hD6 : (I0 x).1<561 → 561≤(I0 x).2 → ∀ part, part∈parts →
      ∃ a, a<6 ∧ lowerRim N a∈part ∧ ∀ a', a'<6 → lowerRim N a'∈part → a'=a) :
    pyHinge (layoutOf P N e) (hingeLab N e (layoutOf P N e) x)=
      some ((I0 x).1, (I0 x).2, hingeLab N e (layoutOf P N e) x) := by
  unfold pyHinge
  rw [layout_incid P N e parts hparts x hx hb hnp hD6]

end ConvexUnfolding.SectionI.Ext.X1H
