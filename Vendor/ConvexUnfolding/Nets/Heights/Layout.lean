module

public import ConvexUnfolding.Nets.Heights.Congruence
public import ConvexUnfolding.Nets.Heights.Transition

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# M3a: the flat layout is the rim reflection of the footprint

Module `ConvexUnfolding.Nets.Heights.Layout`,
namespace `ConvexUnfolding.SectionI.Ext`.

Proved, for every point map `P`, every `N` and every mask `e` (no hypotheses beyond those
displayed):

* `reflectPt_origin`, `reflectPt_end`: the reflection in the line through `o` with direction
  `d` fixes `o` and `o + d` (also for `d = 0`);
* `reflect_det`: a reflection in a line with `d·d ≠ 0` reverses the sign of every triangle
  determinant;
* `ufGroups_disjoint`, `lowerParts_pairwise`: the lower parts (`ufTreeParts`) are pairwise
  disjoint; `lowerParts_sub`: their members lie in `lowerList`;
* **`lower_face_layout`** (M3a): for a face `q` of a lower part `part`, the layout corners are
  the reflections, in the rim line `(P a, P b - P a)` with `(a, b) = partRim N part`, of the
  footprint corners of `q`; and **`lower_face_orig`**: their origins are the footprint corners;
* **`upper_face_layout`**: a face in no lower part keeps its footprint triangle (corner labels,
  points and origins);
* `lowerParts_cover`: for a mask accepted by `decode`, every lower face lies in a lower part.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind

/-! ## 1. Reflections -/

theorem reflectPt_def' (o d p : Q2) : reflectPt o d p =
    add2 o (sub2 (scale2 (2*dot2 (sub2 p o) d/dot2 d d) d) (sub2 p o)) := rfl

theorem reflectPt_origin (o d : Q2) : reflectPt o d o=o := by
  obtain ⟨o1,o2⟩ := o; obtain ⟨d1,d2⟩ := d
  simp only [reflectPt_def',add2_def,sub2_def,scale2_def,dot2_def,Prod.mk.injEq]
  constructor <;> grind

theorem qsq_nonneg (x : Rat) : 0≤x*x := by
  rcases (Rat.le_total : (0:Rat)≤x ∨ x≤0) with h|h
  · exact Rat.mul_nonneg h h
  · have h' : 0≤-x := by grind
    have := Rat.mul_nonneg h' h'
    grind

theorem qsq_sum_eq_zero (x y : Rat) (h : x*x+y*y=0) : x=0 ∧ y=0 := by
  have hx := qsq_nonneg x
  have hy := qsq_nonneg y
  have hx0 : x*x=0 := by grind
  have hy0 : y*y=0 := by grind
  constructor
  · rcases Rat.mul_eq_zero.mp hx0 with h|h <;> exact h
  · rcases Rat.mul_eq_zero.mp hy0 with h|h <;> exact h

theorem dot2_self_ne_zero (d : Q2) (hd : d≠(0,0)) : dot2 d d≠0 := by
  obtain ⟨d1,d2⟩ := d
  intro h
  rw [dot2_def] at h
  obtain ⟨h1,h2⟩ := qsq_sum_eq_zero d1 d2 h
  exact hd (by simp only [h1,h2])

theorem reflectPt_end (o d : Q2) : reflectPt o d (add2 o d)=add2 o d := by
  obtain ⟨o1,o2⟩ := o; obtain ⟨d1,d2⟩ := d
  simp only [reflectPt_def',add2_def,sub2_def,scale2_def,dot2_def,Prod.mk.injEq]
  by_cases h : d1*d1+d2*d2=0
  · obtain ⟨h1,h2⟩ := qsq_sum_eq_zero d1 d2 h
    subst h1; subst h2; constructor <;> grind
  · have e : (o1+d1-o1)*d1+(o2+d2-o2)*d2=d1*d1+d2*d2 := by grind
    have hk : 2*((o1+d1-o1)*d1+(o2+d2-o2)*d2)/(d1*d1+d2*d2)=2 := by rw [e]; grind
    rw [hk]; constructor <;> grind

/-- The rim's second label is fixed by the rim reflection. -/
theorem reflectPt_rim_end (pa pb : Q2) : reflectPt pa (sub2 pb pa) pb=pb := by
  have e : pb=add2 pa (sub2 pb pa) := by
    obtain ⟨a1,a2⟩ := pa; obtain ⟨b1,b2⟩ := pb
    simp only [add2_def,sub2_def,Prod.mk.injEq]; constructor <;> grind
  have := reflectPt_end pa (sub2 pb pa)
  rw [←e] at this; exact this

set_option maxRecDepth 16000 in
/-- **A reflection reverses orientation**: for `d·d ≠ 0`, the reflected triangle has the
opposite determinant. -/
theorem reflect_det (o d p0 p1 p2 : Q2) (hd : dot2 d d≠0) :
    det2 (sub2 (reflectPt o d p1) (reflectPt o d p0)) (sub2 (reflectPt o d p2) (reflectPt o d p0))=
      -det2 (sub2 p1 p0) (sub2 p2 p0) := by
  obtain ⟨o1,o2⟩ := o; obtain ⟨d1,d2⟩ := d
  obtain ⟨x0,y0⟩ := p0; obtain ⟨x1,y1⟩ := p1; obtain ⟨x2,y2⟩ := p2
  simp only [reflectPt_def',add2_def,sub2_def,scale2_def,dot2_def,det2_def] at hd ⊢
  generalize hs0 : 2*((x0-o1)*d1+(y0-o2)*d2)/(d1*d1+d2*d2)=s0
  generalize hs1 : 2*((x1-o1)*d1+(y1-o2)*d2)/(d1*d1+d2*d2)=s1
  generalize hs2 : 2*((x2-o1)*d1+(y2-o2)*d2)/(d1*d1+d2*d2)=s2
  have e0 : s0*(d1*d1+d2*d2)=2*((x0-o1)*d1+(y0-o2)*d2) := by rw [←hs0,Rat.div_mul_cancel hd]
  have e1 : s1*(d1*d1+d2*d2)=2*((x1-o1)*d1+(y1-o2)*d2) := by rw [←hs1,Rat.div_mul_cancel hd]
  have e2 : s2*(d1*d1+d2*d2)=2*((x2-o1)*d1+(y2-o2)*d2) := by rw [←hs2,Rat.div_mul_cancel hd]
  grind

/-! ## 2. List lemmas -/

theorem getD_append_left' {α : Type} (l l' : List α) (n : Nat) (d : α) (h : n<l.length) :
    (l++l').getD n d=l.getD n d := by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem getD_append_single {α : Type} (l : List α) (x d : α) : (l++[x]).getD l.length d=x := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- Lookup in a list extended by a fresh key. -/
theorem lookup_append_fresh (l : List (Nat × Nat)) (v w u : Nat) (hv : l.lookup v=none) :
    (l++[(v,w)]).lookup u=match l.lookup u with
      | some x => some x
      | none => if u=v then some w else none := by
  induction l with
  | nil =>
    simp only [List.nil_append,List.lookup_cons,List.lookup_nil]
    by_cases h : u=v
    · subst h; simp
    · have : (u==v)=false := by simp [h]
      simp [this,h]
  | cons kv l ih =>
    obtain ⟨k,x⟩ := kv
    rw [List.cons_append,List.lookup_cons,List.lookup_cons]
    by_cases hk : u=k
    · subst hk; simp
    · have h1 : (u==k)=false := by simp [hk]
      have hv' : l.lookup v=none := by
        by_cases hvk : v=k
        · subst hvk; simp at hv
        · have : (v==k)=false := by simp [hvk]
          rw [List.lookup_cons,this] at hv; exact hv
      simp only [h1]
      exact ih hv'

/-! ## 3. One reflected part -/

section Reflect
variable (P : Nat → Q2) (nv : Nat)

/-- The rim reflection of the part with rim labels `ab`. -/
def rimRefl (ab : Nat × Nat) (p : Q2) : Q2 := reflectPt (P ab.1) (sub2 (P ab.2) (P ab.1)) p

/-- The layout index `w` stands for the footprint label `v` reflected in the rim `ab`:
either `w = v` is a rim label, or `w` is an appended index whose entry is `(rimRefl (P v), v)`. -/
def Entry (pts : List (Q2 × Nat)) (ab : Nat × Nat) (v w : Nat) : Prop :=
  (w=v ∧ (v=ab.1 ∨ v=ab.2)) ∨
    (nv≤w ∧ w-nv<pts.length ∧ pts.getD (w-nv) ((0,0),0)=(rimRefl P ab (P v), v))

theorem entry_mono (pts more : List (Q2 × Nat)) (ab : Nat × Nat) (v w : Nat) (h : Entry P nv pts ab v w) :
    Entry P nv (pts++more) ab v w := by
  rcases h with h|⟨h1,h2,h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1,?_,?_⟩
    · rw [List.length_append]; omega
    · rw [getD_append_left' _ _ _ _ h2]; exact h3

/-- The step of `reflectPart`'s vertex fold. -/
def rstep (ab : Nat × Nat) (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) :
    List (Q2 × Nat) × List (Nat × Nat) :=
  if (acc.2.lookup v).isSome then acc
  else (acc.1++[(reflectPt (P ab.1) (sub2 (P ab.2) (P ab.1)) (P v), v)], acc.2++[(v, nv+acc.1.length)])

/-- Invariant of the vertex fold: every mapped vertex is an `Entry`; processed vertices are
mapped; the appended list only grows. -/
theorem rfold_inv (ab : Nat × Nat) (vs : List Nat) :
    ∀ acc : List (Q2 × Nat) × List (Nat × Nat),
      (∀ v w, acc.2.lookup v=some w → Entry P nv acc.1 ab v w) →
      let res := vs.foldl (rstep P nv ab) acc
      (∀ v w, res.2.lookup v=some w → Entry P nv res.1 ab v w) ∧
      (∀ v, v∈vs → (res.2.lookup v).isSome) ∧
      (∀ v, (acc.2.lookup v).isSome → (res.2.lookup v).isSome) ∧
      ∃ more, res.1=acc.1++more := by
  induction vs with
  | nil => intro acc h; exact ⟨h,by simp,fun v hv => hv,[],by simp⟩
  | cons v vs ih =>
    intro acc h
    simp only [List.foldl_cons]
    have hstep : (∀ u w, (rstep P nv ab acc v).2.lookup u=some w → Entry P nv (rstep P nv ab acc v).1 ab u w) ∧
        ((rstep P nv ab acc v).2.lookup v).isSome ∧
        (∀ u, (acc.2.lookup u).isSome → ((rstep P nv ab acc v).2.lookup u).isSome) ∧
        ∃ more, (rstep P nv ab acc v).1=acc.1++more := by
      unfold rstep
      split
      · rename_i hs
        exact ⟨h,hs,fun u hu => hu,[],by simp⟩
      · rename_i hs
        have hnone : acc.2.lookup v=none := by
          cases e : acc.2.lookup v with
          | none => rfl
          | some x => rw [e] at hs; simp at hs
        refine ⟨?_,?_,?_,[_],rfl⟩
        · intro u w hu
          simp only [] at hu ⊢
          rw [lookup_append_fresh _ _ _ _ hnone] at hu
          cases e : acc.2.lookup u with
          | some x =>
            rw [e] at hu; simp only [Option.some.injEq] at hu; subst hu
            exact entry_mono P nv _ _ ab u x (h u x e)
          | none =>
            rw [e] at hu
            by_cases huv : u=v
            · subst huv
              simp only [ite_true,Option.some.injEq] at hu; subst hu
              refine Or.inr ⟨by omega,?_,?_⟩
              · rw [List.length_append]; simp
              · rw [show nv+acc.1.length-nv=acc.1.length by omega,getD_append_single]; rfl
            · simp [huv] at hu
        · simp only []
          rw [lookup_append_fresh _ _ _ _ hnone,hnone]; simp
        · intro u hu
          simp only []
          rw [lookup_append_fresh _ _ _ _ hnone]
          cases e : acc.2.lookup u with
          | some x => simp
          | none => rw [e] at hu; simp at hu
    obtain ⟨h1,h2,h3,more,h4⟩ := hstep
    obtain ⟨i1,i2,i3,more',i4⟩ := ih (rstep P nv ab acc v) h1
    refine ⟨i1,?_,fun u hu => i3 u (h3 u hu),more++more',by rw [i4,h4,List.append_assoc]⟩
    intro u hu
    simp only [List.mem_cons] at hu
    rcases hu with rfl|hu
    · exact i3 u h2
    · exact i2 u hu

/-- The three corners of `t` are entries for the three corners of `t0`. -/
def FaceEntry (pts : List (Q2 × Nat)) (ab : Nat × Nat) (t0 t : Tri) : Prop :=
  Entry P nv pts ab t0.1 t.1 ∧ Entry P nv pts ab t0.2.1 t.2.1 ∧ Entry P nv pts ab t0.2.2 t.2.2

theorem faceEntry_mono (pts more : List (Q2 × Nat)) (ab : Nat × Nat) (t0 t : Tri)
    (h : FaceEntry P nv pts ab t0 t) : FaceEntry P nv (pts++more) ab t0 t :=
  ⟨entry_mono P nv _ _ _ _ _ h.1,entry_mono P nv _ _ _ _ _ h.2.1,entry_mono P nv _ _ _ _ _ h.2.2⟩

theorem mapTri_entry (mp : List (Nat × Nat)) (pts : List (Q2 × Nat)) (ab : Nat × Nat) (t0 : Tri)
    (hs : ∀ v, v∈triList t0 → (mp.lookup v).isSome)
    (he : ∀ v w, mp.lookup v=some w → Entry P nv pts ab v w) : FaceEntry P nv pts ab t0 (mapTri mp t0) := by
  have key : ∀ v, v∈triList t0 → Entry P nv pts ab v ((mp.lookup v).getD v) := by
    intro v hv
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (hs v hv)
    rw [hw]; exact he v w hw
  exact ⟨key _ (by simp [triList_def']),key _ (by simp [triList_def']),key _ (by simp [triList_def'])⟩

end Reflect

/-! ## 4. The whole layout -/

/-- Invariant of `layoutOf`'s fold after the parts `D`: faces of processed parts are
`FaceEntry`s of their footprint faces, all other faces are footprint faces, 1797 faces. -/
def OInv (P : Nat → Q2) (N : Nat) (D : List (List Nat × (Nat × Nat))) (st : LayoutState) : Prop :=
  st.2.1.length=1797 ∧
  (∀ pr, pr∈D → ∀ q, q∈pr.1 → q<1797 →
    FaceEntry P (901+N) st.1 pr.2 ((extFaces N).getD q (0,0,0)) (st.2.1.getD q (0,0,0))) ∧
  (∀ q, (∀ pr, pr∈D → q∉pr.1) → st.2.1.getD q (0,0,0)=(extFaces N).getD q (0,0,0))

theorem extFaces_length (N : Nat) : (extFaces N).length=1797 := by
  unfold extFaces; rw [List.length_map]; exact lengths_ok.2.2.1

theorem verts_mem (N : Nat) (part : List Nat) (q : Nat) (hq : q∈part) (v : Nat)
    (hv : v∈triList ((extFaces N).getD q (0,0,0))) :
    v∈((part.flatMap (fun q => triList ((extFaces N).getD q (0,0,0)))).mergeSort
      (fun x y => decide (x≤y))).eraseDups := by
  apply List.mem_eraseDups.mpr
  apply List.mem_mergeSort.mpr
  exact List.mem_flatMap.mpr ⟨q,hq,hv⟩

theorem reflectPart_eq (P : Nat → Q2) (nv : Nat) (orig : List Tri) (st : LayoutState)
    (pr : List Nat × (Nat × Nat)) :
    reflectPart P nv orig st pr=
      let verts := ((pr.1.flatMap (fun q => triList (orig.getD q (0,0,0)))).mergeSort
        (fun x y => decide (x≤y))).eraseDups
      let res := verts.foldl (rstep P nv pr.2) (st.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)])
      (res.1, (List.range st.2.1.length).map (fun q =>
        if pr.1.contains q then mapTri res.2 (orig.getD q (0,0,0)) else st.2.1.getD q (0,0,0)),
        st.2.2++[res.2]) := rfl

theorem getD_range_map {α : Type} (n q : Nat) (hq : q<n) (f : Nat → α) (d : α) :
    ((List.range n).map f).getD q d=f q := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hq]; rfl

theorem oinv_step (P : Nat → Q2) (N : Nat) (D : List (List Nat × (Nat × Nat))) (st : LayoutState)
    (pr : List Nat × (Nat × Nat)) (hdis : ∀ pr', pr'∈D → ∀ q, q∈pr.1 → q∉pr'.1)
    (h : OInv P N D st) : OInv P N (D++[pr]) (reflectPart P (901+N) (extFaces N) st pr) := by
  obtain ⟨hlen,hD,hrest⟩ := h
  rw [reflectPart_eq]
  simp only []
  have hinit : ∀ v w, ([(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)] : List (Nat × Nat)).lookup v=some w →
      Entry P (901+N) st.1 pr.2 v w := by
    intro v w hv
    rw [List.lookup_cons] at hv
    by_cases h1 : v=pr.2.1
    · subst h1; simp at hv; subst hv; exact Or.inl ⟨rfl,Or.inl rfl⟩
    · have : (v==pr.2.1)=false := by simp [h1]
      rw [this,List.lookup_cons] at hv
      by_cases h2 : v=pr.2.2
      · subst h2; simp at hv; subst hv; exact Or.inl ⟨rfl,Or.inr rfl⟩
      · have : (v==pr.2.2)=false := by simp [h2]
        simp [this] at hv
  obtain ⟨f1,f2,_,more,f4⟩ := rfold_inv P (901+N) pr.2 _ (st.1, [(pr.2.1,pr.2.1),(pr.2.2,pr.2.2)]) hinit
  refine ⟨by rw [List.length_map,List.length_range]; exact hlen,?_,?_⟩
  · intro pr' hpr' q hq hq1797
    rw [getD_range_map _ _ (by omega)]
    rcases List.mem_append.mp hpr' with hold|hnew
    · have hnq : pr.1.contains q=false := by
        cases e : pr.1.contains q with
        | false => rfl
        | true => exact absurd hq (hdis pr' hold q (by simpa using e))
      rw [hnq]; simp only [Bool.false_eq_true,ite_false]
      rw [f4]; exact faceEntry_mono P _ _ _ _ _ _ (hD pr' hold q hq hq1797)
    · have e : pr'=pr := by simpa using hnew
      subst e
      have hc : pr'.1.contains q=true := by simpa using hq
      rw [hc]; simp only [ite_true]
      exact mapTri_entry P (901+N) _ _ pr'.2 _ (fun v hv => f2 v (verts_mem N pr'.1 q hq v hv)) f1
  · intro q hq
    by_cases hq1797 : q<1797
    · rw [getD_range_map _ _ (by omega)]
      have hnq : pr.1.contains q=false := by
        cases e : pr.1.contains q with
        | false => rfl
        | true => exact absurd (by simpa using e) (hq pr (by simp))
      rw [hnq]; simp only [Bool.false_eq_true,ite_false]
      exact hrest q (fun pr' hpr' => hq pr' (List.mem_append_left _ hpr'))
    · rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [List.length_map,List.length_range]; omega),
        List.getElem?_eq_none (by rw [extFaces_length]; omega)]

/-- Pairwise disjointness of the first components. -/
def PartsDisjoint (l : List (List Nat × (Nat × Nat))) : Prop :=
  l.Pairwise (fun x y => ∀ q, q∈x.1 → q∉y.1)

theorem oinv_fold (P : Nat → Q2) (N : Nat) :
    ∀ (l D : List (List Nat × (Nat × Nat))) (st : LayoutState), PartsDisjoint (D++l) → OInv P N D st →
      OInv P N (D++l) (l.foldl (reflectPart P (901+N) (extFaces N)) st)
  | [], D, st, _, h => by simpa using h
  | pr::l, D, st, hdis, h => by
    simp only [List.foldl_cons]
    have hdis' : PartsDisjoint ((D++[pr])++l) := by simpa using hdis
    have hpr : ∀ pr', pr'∈D → ∀ q, q∈pr.1 → q∉pr'.1 := by
      intro pr' hpr' q hq hq'
      have := List.pairwise_append.mp hdis
      exact this.2.2 pr' hpr' pr (by simp) q hq' hq
    have := oinv_fold P N l (D++[pr]) _ hdis' (oinv_step P N D st pr hpr h)
    simpa using this

theorem oinv_init (P : Nat → Q2) (N : Nat) : OInv P N [] ([], extFaces N, []) :=
  ⟨extFaces_length N,by simp,fun _ _ => rfl⟩

/-! ## 5. The lower parts: disjoint, inside `lowerList`, covering for decoded masks -/

theorem ufGroups_sub (Vl rep : List Nat) : ∀ part, part∈ufGroups Vl rep → ∀ q, q∈part → q∈Vl := by
  intro part hp q hq
  unfold ufGroups at hp
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hp
  exact (List.mem_filter.mp hq).1

theorem ufGroups_disjoint (Vl rep : List Nat) (hnd : Vl.Nodup) :
    (ufGroups Vl rep).Pairwise (fun x y => ∀ q, q∈x → q∉y) := by
  unfold ufGroups
  rw [List.pairwise_map]
  have hmnd : (minima (ufFind rep) Vl).Nodup := hnd.filter _
  refine List.Pairwise.imp_of_mem ?_ hmnd
  intro f f' hf hf' hne q hq hq'
  have e1 := (List.mem_filter.mp hq).2
  have e2 := (List.mem_filter.mp hq').2
  simp only [beq_iff_eq] at e1 e2
  have hf1 := List.mem_filter.mp hf
  have hf1' := List.mem_filter.mp hf'
  exact hne (min_unique (ufFind rep) Vl hf1.1 hf1'.1 hf1.2 hf1'.2 (by rw [←e1,←e2]))

theorem lowerList_nodup : lowerList.Nodup := List.nodup_range.filter _

theorem lowerParts_pairwise (N : Nat) (e : List Bool) :
    (lowerParts N e).Pairwise (fun x y => ∀ q, q∈x → q∉y) := by
  unfold lowerParts ufTreeParts
  cases h : ufRun (List.range 1797) (selEdges N e lowerV) with
  | none => simp
  | some rep => simpa using ufGroups_disjoint lowerList rep lowerList_nodup

theorem lowerParts_sub (N : Nat) (e : List Bool) :
    ∀ part, part∈lowerParts N e → ∀ q, q∈part → q∈lowerList := by
  unfold lowerParts ufTreeParts
  cases h : ufRun (List.range 1797) (selEdges N e lowerV) with
  | none => simp
  | some rep => simpa using ufGroups_sub lowerList rep

theorem zip_self_map {α β : Type} (g : α → β) : ∀ l : List α, l.zip (l.map g)=l.map (fun a => (a, g a))
  | [] => rfl
  | a::l => by simp [zip_self_map g l]

theorem partsDisjoint_layout (N : Nat) (e : List Bool) :
    PartsDisjoint ((lowerParts N e).zip ((lowerParts N e).map (partRim N))) := by
  unfold PartsDisjoint
  rw [zip_self_map,List.pairwise_map]
  exact lowerParts_pairwise N e

theorem selEdges_lower (N : Nat) (e : List Bool) :
    ∀ p, p∈selEdges N e lowerV → p.1<1797 ∧ p.2<1797 ∧ lowerV p.1=true ∧ lowerV p.2=true := by
  intro p hp
  unfold selEdges at hp
  obtain ⟨x,_,hx⟩ := List.mem_filterMap.mp hp
  split at hx
  · rename_i hc
    simp only [Option.some.injEq] at hx; subst hx
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨_,h1⟩,h2⟩ := hc
    refine ⟨?_,?_,h1,h2⟩
    · unfold lowerV at h1; simp only [Bool.and_eq_true,decide_eq_true_eq] at h1; exact h1.2
    · unfold lowerV at h2; simp only [Bool.and_eq_true,decide_eq_true_eq] at h2; exact h2.2
  · simp at hx

/-- **For a decoded mask every lower face lies in a lower part** (D6 + `treeParts_eq_uf`). -/
theorem lowerParts_cover (N : Nat) (e : List Bool) (hd : decode N e=true) :
    ∀ q, q∈lowerList → ∃ part, part∈lowerParts N e ∧ q∈part := by
  intro q hq
  have h6 : treeParts 1797 lowerV (selEdges N e lowerV)=some 6 := by
    unfold decode at hd
    have h := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp hd).1).1).1).2
    exact beq_iff_eq.mp h
  rw [treeParts_eq_uf 1797 lowerV _ (selEdges_lower N e)] at h6
  unfold lowerParts ufTreeParts
  cases h : ufRun (List.range 1797) (selEdges N e lowerV) with
  | none => unfold ufTreeParts at h6; rw [h] at h6; simp at h6
  | some rep =>
    simp only [Option.map_some,Option.getD_some]
    obtain ⟨m,hm,hmc⟩ := minima_mem (ufFind rep) lowerList q hq
    refine ⟨lowerList.filter (fun g => ufFind rep g==ufFind rep m),?_,?_⟩
    · unfold ufGroups; exact List.mem_map.mpr ⟨m,hm,rfl⟩
    · exact List.mem_filter.mpr ⟨hq,by simp [hmc]⟩

/-! ## 6. M3a: lower faces are rim reflections, upper faces are footprint faces -/

theorem layout_oinv (P : Nat → Q2) (N : Nat) (e : List Bool) :
    OInv P N ((lowerParts N e).zip ((lowerParts N e).map (partRim N))) (layoutOf P N e) := by
  have := oinv_fold P N ((lowerParts N e).zip ((lowerParts N e).map (partRim N))) [] _
    (by simpa using partsDisjoint_layout N e) (oinv_init P N)
  unfold layoutOf
  simpa using this

theorem lowerList_lt (q : Nat) (hq : q∈lowerList) : 561≤q ∧ q<1797 := by
  have := (List.mem_filter.mp hq).2
  unfold lowerV at this; simp only [Bool.and_eq_true,decide_eq_true_eq] at this; exact this

/-- An `Entry` of the final layout gives the layout point and origin. -/
theorem entry_lpt (P : Nat → Q2) (N : Nat) (L : LayoutState) (ab : Nat × Nat) (hab : ab.1<285 ∧ ab.2<285)
    (v w : Nat) (h : Entry P (901+N) L.1 ab v w) :
    lpt P N L w=rimRefl P ab (P v) ∧ lorig N L w=v := by
  rcases h with ⟨rfl,hv⟩|⟨h1,_,h3⟩
  · have hw : w<901+N := by rcases hv with rfl|rfl <;> omega
    have e1 : lpt P N L w=P w := by unfold lpt; simp only [hw,↓reduceIte]
    have e2 : lorig N L w=w := by unfold lorig; simp only [hw,↓reduceIte]
    rw [e1,e2]
    refine ⟨?_,rfl⟩
    unfold rimRefl
    rcases hv with rfl|rfl
    · exact (reflectPt_origin _ _).symm
    · exact (reflectPt_rim_end _ _).symm
  · have hw : ¬ w<901+N := by omega
    have e1 : lpt P N L w=(L.1.getD (w-(901+N)) ((0,0),0)).1 := by unfold lpt; simp only [hw,↓reduceIte]
    have e2 : lorig N L w=(L.1.getD (w-(901+N)) ((0,0),0)).2 := by unfold lorig; simp only [hw,↓reduceIte]
    rw [e1,e2,h3]
    exact ⟨rfl,rfl⟩

theorem faceEntry_of_part (P : Nat → Q2) (N : Nat) (e : List Bool) (part : List Nat)
    (hpart : part∈lowerParts N e) (q : Nat) (hq : q∈part) :
    FaceEntry P (901+N) (layoutOf P N e).1 (partRim N part) ((extFaces N).getD q (0,0,0))
      (lface (layoutOf P N e) q) := by
  have hq1797 := (lowerList_lt q (lowerParts_sub N e part hpart q hq)).2
  have hmem : (part, partRim N part)∈(lowerParts N e).zip ((lowerParts N e).map (partRim N)) := by
    rw [zip_self_map]; exact List.mem_map.mpr ⟨part,hpart,rfl⟩
  exact (layout_oinv P N e).2.1 _ hmem q hq hq1797

/-- **M3a (points).** For a face `q` of a lower part, the layout triangle is the rim reflection
of the footprint triangle: with `(a, b) = partRim N part`,
`lpt` of the layout corners `= reflectPt (P a) (P b - P a) (P v)` for the footprint corners `v`. -/
theorem lower_face_layout (P : Nat → Q2) (N : Nat) (e : List Bool) (part : List Nat)
    (hpart : part∈lowerParts N e) (q : Nat) (hq : q∈part) :
    (triList (lface (layoutOf P N e) q)).map (lpt P N (layoutOf P N e))=
      (triList ((extFaces N).getD q (0,0,0))).map (fun v =>
        reflectPt (P (partRim N part).1) (sub2 (P (partRim N part).2) (P (partRim N part).1)) (P v)) := by
  have h := faceEntry_of_part P N e part hpart q hq
  have hab := partRim_small N part
  simp only [triList_def',List.map_cons,List.map_nil]
  rw [(entry_lpt P N _ _ hab _ _ h.1).1,(entry_lpt P N _ _ hab _ _ h.2.1).1,(entry_lpt P N _ _ hab _ _ h.2.2).1]
  rfl

/-- **M3a (origins).** The origins of the layout corners of a lower-part face are its
footprint corners. -/
theorem lower_face_orig (P : Nat → Q2) (N : Nat) (e : List Bool) (part : List Nat)
    (hpart : part∈lowerParts N e) (q : Nat) (hq : q∈part) :
    (triList (lface (layoutOf P N e) q)).map (lorig N (layoutOf P N e))=triList ((extFaces N).getD q (0,0,0)) := by
  have h := faceEntry_of_part P N e part hpart q hq
  have hab := partRim_small N part
  simp only [triList_def',List.map_cons,List.map_nil]
  rw [(entry_lpt P N _ _ hab _ _ h.1).2,(entry_lpt P N _ _ hab _ _ h.2.1).2,(entry_lpt P N _ _ hab _ _ h.2.2).2]

/-- **Upper faces (and faces in no lower part) keep their footprint triangle.** -/
theorem upper_face_layout (P : Nat → Q2) (N : Nat) (e : List Bool) (q : Nat)
    (hq : ∀ part, part∈lowerParts N e → q∉part) :
    lface (layoutOf P N e) q=(extFaces N).getD q (0,0,0) := by
  apply (layout_oinv P N e).2.2 q
  intro pr hpr
  rw [zip_self_map] at hpr
  obtain ⟨part,hp,rfl⟩ := List.mem_map.mp hpr
  exact hq part hp

theorem upper_not_in_parts (N : Nat) (e : List Bool) (q : Nat) (hq : q<561) :
    ∀ part, part∈lowerParts N e → q∉part := by
  intro part hp hqp
  have := (lowerList_lt q (lowerParts_sub N e part hp q hqp)).1
  omega

end ConvexUnfolding.SectionI.Ext
