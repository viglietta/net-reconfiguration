module

public import ConvexUnfolding.Nets.FixedSupport.LabelPoints
public import ConvexUnfolding.Polyhedron.Source.SourceLabelAllocation

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Reference corners of the fixed history as a label function

Module `ConvexUnfolding.Nets.Body.LabelFn`,
namespace `ConvexUnfolding.SectionI.Con.RefSem`.

The replay `rhist ap macroRef (planItems relief)` (`ConvexUnfolding.Nets.FixedSupport.ReferenceHistory`)
describes the reference corners of the inherited fixed history facet by facet. Here the same
replay is described **by vertex label**:

* `ptStep ap P rc r`: the label function `P` updated at the new vertex label of recipe `rc` with
  the apex `rapex ap` over the parent labels (inherited coefficients, height increment `r`);
* `ptRun ap rr k rs P`: the 887 updates in order (`rr k` is the increment of birth `k`);
* `LabelFn fs ls P`: every facet of `fs` has corners `P` of its label triple in `ls`;
* `replay_labelFn` (generic carrier `Z`, generic `ap`): a schedule with fresh vertex labels
  carries `LabelFn` through `rhist` and `labelRun`;
* `labelOf`, `consistent_labelFn`: a label-consistent list has the label function `labelOf`;
* **`actual_labelFn`**: for the actual macro execution, EVERY relief function `relief` and the
  inherited output `out` of `CyclicHistory.history (MacroCircuitLift.facets env) (fixedActions relief)`,
  `LabelFn (out.map refFacet) labels14 (fixedPt relief)` with
  `fixedPt relief := ptRun ratAp relief 0 plan macroPt`;
* **`labels14_cover`**: every fixed label `w < 901` is a corner of some triple of `labels14`
  (structural: labels never disappear in `labelRun`; no kernel enumeration).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con.RefSem

open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionI.FixedSupportCompletion
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData
open ConvexUnfolding.SectionC.CyclicHistory
open ConvexUnfolding.SectionC.LiteralStellarBirth
open ConvexUnfolding.SectionC.CircuitProgram

section Generic
variable {Z : Type}

/-- The scheduled item of recipe `rc` with height increment `r` (as in `planItemsFrom`). -/
def itemOf (rc : Recipe) (r : Z) : RItem Z :=
  let c := coefficientAt coefficients rc.coefficient rc.swap
  ⟨rc.address.facetIndex,rc.address.turn,c.b0,c.b1,c.b2,r⟩

theorem itemOf_apply (rc : Recipe) (r : Z) :
    itemOf rc r=⟨rc.address.facetIndex,rc.address.turn,(coefficientAt coefficients rc.coefficient rc.swap).b0,
      (coefficientAt coefficients rc.coefficient rc.swap).b1,
      (coefficientAt coefficients rc.coefficient rc.swap).b2,r⟩ := by
  simp only [itemOf]

/-- The facet of `P`-points over a label triple. -/
def facetOf (P : Nat → RPt Z) (t : Labels) : RFacet Z := ⟨P t.1,P t.2.1,P t.2.2⟩

/-- One birth on a label function: the new label gets the apex over its parent labels. -/
def ptStep (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (P : Nat → RPt Z) (rc : Recipe) (r : Z) :
    Nat → RPt Z :=
  fun w => if w=rc.address.vertex then rapex ap (facetOf P rc.address.parent) (itemOf rc r) else P w

/-- All births of a recipe list, in order; birth `k` has increment `rr k`. -/
def ptRun (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (rr : Nat → Z) :
    Nat → List Recipe → (Nat → RPt Z) → Nat → RPt Z
  | _,[],P => P
  | k,rc::rcs,P => ptRun ap rr (k+1) rcs (ptStep ap P rc (rr k))

theorem ptRun_nil (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (rr : Nat → Z) (k : Nat)
    (P : Nat → RPt Z) : ptRun ap rr k [] P=P := rfl

theorem ptRun_cons (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (rr : Nat → Z) (k : Nat)
    (rc : Recipe) (rcs : List Recipe) (P : Nat → RPt Z) :
    ptRun ap rr k (rc::rcs) P=ptRun ap rr (k+1) rcs (ptStep ap P rc (rr k)) := rfl

theorem ptRun_append (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (rr : Nat → Z) :
    ∀ (k : Nat) (as bs : List Recipe) (P : Nat → RPt Z),
      ptRun ap rr k (as++bs) P=ptRun ap rr (k+as.length) bs (ptRun ap rr k as P)
  | k,[],bs,P => by simp only [List.nil_append,List.length_nil,Nat.add_zero,ptRun_nil]
  | k,a::as,bs,P => by
    simp only [List.cons_append,ptRun_cons,List.length_cons]
    rw [ptRun_append ap rr (k+1) as bs]
    rw [show k+1+as.length=k+(as.length+1) by omega]

/-- Labels not born in `rs` keep their value. -/
theorem ptRun_outside (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (rr : Nat → Z) :
    ∀ (k : Nat) (rs : List Recipe) (P : Nat → RPt Z) (w : Nat),
      w∉rs.map (fun r => r.address.vertex) → ptRun ap rr k rs P w=P w
  | _,[],_,_,_ => rfl
  | k,rc::rcs,P,w,hw => by
    simp only [List.map_cons,List.mem_cons,not_or] at hw
    rw [ptRun_cons,ptRun_outside ap rr (k+1) rcs _ w hw.2]
    simp only [ptStep,hw.1,↓reduceIte]

/-- Facet `f` carries the `P`-points of its label triple `t`. -/
def FacetAt (P : Nat → RPt Z) (f : RFacet Z) (t : Labels) : Prop :=
  f.p0=P t.1 ∧ f.p1=P t.2.1 ∧ f.p2=P t.2.2

/-- Every facet carries the `P`-points of its labels. -/
def LabelFn (fs : List (RFacet Z)) (ls : List Labels) (P : Nat → RPt Z) : Prop :=
  Rel2 (FacetAt P) fs ls

theorem rel2_congr {α β : Type} (R R' : α → β → Prop) :
    ∀ (as : List α) (bs : List β), Rel2 R as bs → (∀ a b, b∈bs → R a b → R' a b) → Rel2 R' as bs
  | [],[],_,_ => trivial
  | a::as,b::bs,h,hR => ⟨hR a b List.mem_cons_self h.1,
      rel2_congr R R' as bs h.2 (fun a' b' hb hr => hR a' b' (List.mem_cons_of_mem _ hb) hr)⟩
  | [],_::_,h,_ => by simp [Rel2] at h
  | _::_,[],h,_ => by simp [Rel2] at h

theorem rel2_of_zip {α β : Type} (R : α → β → Prop) :
    ∀ (as : List α) (bs : List β), as.length=bs.length → (∀ a b, (a,b)∈as.zip bs → R a b) →
      Rel2 R as bs
  | [],[],_,_ => trivial
  | a::as,b::bs,hl,h => ⟨h a b (by simp),rel2_of_zip R as bs (by simpa using hl)
      (fun a' b' hm => h a' b' (by simp only [List.zip_cons_cons,List.mem_cons]; exact Or.inr hm))⟩
  | [],_::_,hl,_ => by simp at hl
  | _::_,[],hl,_ => by simp at hl

theorem rel2_getElem {α β : Type} (R : α → β → Prop) (as : List α) (bs : List β) (i : Nat)
    (a : α) (b : β) (h : Rel2 R as bs) (ha : as[i]?=some a) (hb : bs[i]?=some b) : R a b := by
  obtain ⟨a',ha',hr⟩ := rel2_get R as bs i b h hb
  rw [ha] at ha'
  cases Option.some.inj ha'
  exact hr

theorem facetAt_rotate (P : Nat → RPt Z) (r : Turn) (f : RFacet Z) (t : Labels)
    (h : FacetAt P f t) : FacetAt P (rrotate r f) (rotateLabels r t) := by
  obtain ⟨h0,h1,h2⟩ := h
  cases r
  · exact ⟨h0,h1,h2⟩
  · exact ⟨h1,h2,h0⟩
  · exact ⟨h2,h0,h1⟩

theorem facetAt_eq (P : Nat → RPt Z) (f : RFacet Z) (t : Labels) (h : FacetAt P f t) :
    f=facetOf P t := by
  obtain ⟨h0,h1,h2⟩ := h
  cases f
  simp only [facetOf] at h0 h1 h2 ⊢
  rw [h0,h1,h2]

theorem labelsIn_step (ls : List Labels) (seen : List Nat) (idx : Nat) (r : Turn) (t parent : Labels)
    (v : Nat) (hin : LabelsIn ls seen) (ht : ls[idx]?=some t) (hp : rotateLabels r t=parent) :
    LabelsIn (ls.take idx++children parent v++ls.drop (idx+1)) (seen++[v]) := by
  have htl : t∈ls := List.mem_of_getElem? ht
  intro u hu
  simp only [List.mem_append] at hu
  have hsub : ∀ n, n∈seen → n∈seen++[v] := fun n hn => List.mem_append_left _ hn
  rcases hu with (hu|hu)|hu
  · have h := hin u (List.mem_of_mem_take hu)
    exact ⟨hsub _ h.1,hsub _ h.2.1,hsub _ h.2.2⟩
  · rw [← hp] at hu
    exact split_labels _ v seen (rotate_labelsIn r t seen (hin t htl)) u hu
  · have h := hin u (List.mem_of_mem_drop hu)
    exact ⟨hsub _ h.1,hsub _ h.2.1,hsub _ h.2.2⟩

/-- **Label-function replay**: a schedule with fresh vertex labels carries `LabelFn`. -/
theorem replay_labelFn (ap : Rat → Rat → Rat → Z → Z → Z → Z → Z) (rr : Nat → Z) :
    ∀ (rs : List Recipe) (k : Nat) (fs : List (RFacet Z)) (ls lsOut : List Labels)
      (seen : List Nat) (out : List (RFacet Z)) (P : Nat → RPt Z),
      LabelFn fs ls P → LabelsIn ls seen →
      (seen++rs.map (fun r => r.address.vertex)).Nodup →
      labelRun ls (rs.map Recipe.address)=some lsOut →
      rhist ap fs (planItemsFrom rr k rs)=some out → LabelFn out lsOut (ptRun ap rr k rs P) := by
  intro rs
  induction rs with
  | nil =>
    intro k fs ls lsOut seen out P hP _ _ hl hr
    cases Option.some.inj hl
    cases Option.some.inj hr
    exact hP
  | cons rc rcs ih =>
    intro k fs ls lsOut seen out P hP hin hnd hl hr
    simp only [List.map_cons,labelRun] at hl
    obtain ⟨ls1,hstep,hrest⟩ := Option.bind_eq_some_iff.mp hl
    unfold labelStep at hstep
    obtain ⟨t,ht,hstep⟩ := Option.bind_eq_some_iff.mp hstep
    split at hstep
    next hrot =>
      cases Option.some.inj hstep
      simp only [planItemsFrom] at hr
      rw [rhist_cons] at hr
      obtain ⟨mid,hmid,hrest'⟩ := Option.bind_eq_some_iff.mp hr
      rw [rstep_eq] at hmid
      obtain ⟨f,hf,hmid⟩ := Option.map_eq_some_iff.mp hmid
      subst hmid
      simp only [List.map_cons] at hnd
      have hv : rc.address.vertex∉seen := by
        intro hmem
        exact (List.nodup_append.mp hnd).2.2 _ hmem _ (List.mem_cons_self) rfl
      have hnd' : (seen++[rc.address.vertex]++rcs.map (fun r => r.address.vertex)).Nodup := by
        simpa only [List.append_assoc,List.singleton_append] using hnd
      -- the selected facet and its rotation
      have hft : FacetAt P f t := rel2_getElem _ fs ls _ f t hP hf ht
      have hrf : FacetAt P (rrotate rc.address.turn f) rc.address.parent := by
        rw [← hrot]; exact facetAt_rotate P _ f t hft
      have htl : t∈ls := List.mem_of_getElem? ht
      have hpar := rotate_labelsIn rc.address.turn t seen (hin t htl)
      rw [hrot] at hpar
      -- the updated label function agrees with `P` on every old label
      let P' := ptStep ap P rc (rr k)
      have hP'old : ∀ n, n∈seen → P' n=P n := by
        intro n hn
        have hne : n≠rc.address.vertex := fun he => hv (he ▸ hn)
        simp only [P',ptStep,hne,↓reduceIte]
      have hP' : LabelFn fs ls P' := by
        apply rel2_congr _ _ fs ls hP
        intro a b hb hab
        have hbs := hin b hb
        obtain ⟨h0,h1,h2⟩ := hab
        exact ⟨h0.trans (hP'old _ hbs.1).symm,h1.trans (hP'old _ hbs.2.1).symm,
          h2.trans (hP'old _ hbs.2.2).symm⟩
      have hapex : rapex ap (rrotate rc.address.turn f)
          ⟨rc.address.facetIndex,rc.address.turn,(coefficientAt coefficients rc.coefficient rc.swap).b0,
            (coefficientAt coefficients rc.coefficient rc.swap).b1,
            (coefficientAt coefficients rc.coefficient rc.swap).b2,rr k⟩=P' rc.address.vertex := by
        simp only [P',ptStep,↓reduceIte]
        rw [facetAt_eq P _ _ hrf]
        rfl
      have hchild : LabelFn (rsplit ap (rrotate rc.address.turn f)
          ⟨rc.address.facetIndex,rc.address.turn,(coefficientAt coefficients rc.coefficient rc.swap).b0,
            (coefficientAt coefficients rc.coefficient rc.swap).b1,
            (coefficientAt coefficients rc.coefficient rc.swap).b2,rr k⟩)
          (children rc.address.parent rc.address.vertex) P' := by
        obtain ⟨r0,r1,r2⟩ := hrf
        have e0 := hP'old _ hpar.1
        have e1 := hP'old _ hpar.2.1
        have e2 := hP'old _ hpar.2.2
        simp only [LabelFn,rsplit,children,Rel2,FacetAt]
        rw [hapex]
        exact ⟨⟨r1.trans e1.symm,r2.trans e2.symm,rfl⟩,⟨r2.trans e2.symm,r0.trans e0.symm,rfl⟩,
          ⟨r0.trans e0.symm,r1.trans e1.symm,rfl⟩,trivial⟩
      have hmidrel : LabelFn (fs.take rc.address.facetIndex ++ rsplit ap (rrotate rc.address.turn f)
          ⟨rc.address.facetIndex,rc.address.turn,(coefficientAt coefficients rc.coefficient rc.swap).b0,
            (coefficientAt coefficients rc.coefficient rc.swap).b1,
            (coefficientAt coefficients rc.coefficient rc.swap).b2,rr k⟩ ++
            fs.drop (rc.address.facetIndex+1))
          (ls.take rc.address.facetIndex++children rc.address.parent rc.address.vertex++
            ls.drop (rc.address.facetIndex+1)) P' :=
        rel2_append _ _ _ _ _ (rel2_append _ _ _ _ _ (rel2_take _ fs ls _ hP') hchild)
          (rel2_drop _ fs ls _ hP')
      have hin' := labelsIn_step ls seen rc.address.facetIndex rc.address.turn t rc.address.parent
        rc.address.vertex hin ht hrot
      rw [ptRun_cons]
      exact ih (k+1) _ _ lsOut _ out P' hmidrel hin' hnd' hrest hrest'
    next => simp at hstep

end Generic

/-! ### Label function of a label-consistent list -/

/-- The point of label `j` in the facet `f` with label triple `t`, if any. -/
def cornerSel (j : Nat) (f : RFacet Rat) (t : Labels) : Option (RPt Rat) :=
  if t.1=j then some f.p0 else if t.2.1=j then some f.p1 else if t.2.2=j then some f.p2 else none

/-- The first corner carrying label `j` (zero point if none). -/
def labelOf (fs : List (RFacet Rat)) (ls : List Labels) (j : Nat) : RPt Rat :=
  ((fs.zip ls).findSome? (fun p => cornerSel j p.1 p.2)).getD ⟨0,0,0⟩

theorem cornerSel_cornerAt (j : Nat) (f : RFacet Rat) (t : Labels) (p : RPt Rat)
    (h : cornerSel j f t=some p) : CornerAt f t j p := by
  unfold cornerSel at h
  by_cases a : t.1=j
  · simp only [a,↓reduceIte,Option.some.injEq] at h; exact Or.inl ⟨a,h⟩
  · simp only [a,↓reduceIte] at h
    by_cases b : t.2.1=j
    · simp only [b,↓reduceIte,Option.some.injEq] at h; exact Or.inr (Or.inl ⟨b,h⟩)
    · simp only [b,↓reduceIte] at h
      by_cases c : t.2.2=j
      · simp only [c,↓reduceIte,Option.some.injEq] at h; exact Or.inr (Or.inr ⟨c,h⟩)
      · simp only [c,↓reduceIte,reduceCtorEq] at h

theorem cornerSel_isSome (j : Nat) (f : RFacet Rat) (t : Labels) (p : RPt Rat)
    (h : CornerAt f t j p) : ∃ q, cornerSel j f t=some q := by
  unfold cornerSel
  by_cases a : t.1=j
  · exact ⟨f.p0,by simp only [a,↓reduceIte]⟩
  · by_cases b : t.2.1=j
    · exact ⟨f.p1,by simp only [a,b,↓reduceIte]⟩
    · have c : t.2.2=j := by
        rcases h with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
        · exact absurd h a
        · exact absurd h b
        · exact h
      exact ⟨f.p2,by simp only [a,b,c,↓reduceIte]⟩

theorem labelOf_corner (fs : List (RFacet Rat)) (ls : List Labels) (hc : Consistent fs ls)
    (f : RFacet Rat) (t : Labels) (hm : (f,t)∈fs.zip ls) (j : Nat) (p : RPt Rat)
    (hp : CornerAt f t j p) : labelOf fs ls j=p := by
  unfold labelOf
  cases h : (fs.zip ls).findSome? (fun p => cornerSel j p.1 p.2) with
  | none =>
    have h0 := List.findSome?_eq_none_iff.mp h (f,t) hm
    obtain ⟨q,hq⟩ := cornerSel_isSome j f t p hp
    rw [hq] at h0
    cases h0
  | some q =>
    obtain ⟨⟨f',t'⟩,hm',hq⟩ := List.exists_of_findSome?_eq_some h
    exact hc f' t' f t j q p hm' hm (cornerSel_cornerAt j f' t' q hq) hp

theorem consistent_labelFn (fs : List (RFacet Rat)) (ls : List Labels) (hl : fs.length=ls.length)
    (hc : Consistent fs ls) : LabelFn fs ls (labelOf fs ls) := by
  apply rel2_of_zip _ fs ls hl
  intro f t hm
  exact ⟨(labelOf_corner fs ls hc f t hm t.1 f.p0 (Or.inl ⟨rfl,rfl⟩)).symm,
    (labelOf_corner fs ls hc f t hm t.2.1 f.p1 (Or.inr (Or.inl ⟨rfl,rfl⟩))).symm,
    (labelOf_corner fs ls hc f t hm t.2.2 f.p2 (Or.inr (Or.inr ⟨rfl,rfl⟩))).symm⟩

/-! ### The actual fixed geometry -/

/-- The macro reference points by label. -/
def macroPt : Nat → RPt Rat := labelOf macroRef macroLabels

/-- **The reference points of the fixed vertices by label**, for the relief function `relief`:
the macro points, then the 887 apexes `Σ b_i P(parent_i) + (0,0,relief k)` in plan order. -/
def fixedPt (relief : Nat → Rat) : Nat → RPt Rat := ptRun ratAp relief 0 plan macroPt

theorem macro_labelFn : LabelFn macroRef macroLabels macroPt :=
  consistent_labelFn macroRef macroLabels macro_consistent.1 macro_consistent.2

/-- **Label semantics of the actual fixed history**: for every relief function, every facet
of the inherited output carries, at the reference parameter, the points `fixedPt relief` of its
inherited labels `labels14`. -/
theorem actual_labelFn (env : List Node) (hrun : run [] MacroCircuitData.program=some env)
    (relief : Nat → Rat) (out : List EFacet)
    (hh : history (MacroCircuitLift.facets env) (fixedActions relief)=some out) :
    LabelFn (out.map refFacet) labels14 (fixedPt relief) :=
  replay_labelFn ratAp relief plan 0 macroRef macroLabels labels14 macroVertices
    (out.map refFacet) macroPt macro_labelFn macro_labelsIn fixed_vertex_labels_fresh
    plan_label_replay (fixed_reference env hrun relief out hh)

/-! ### Coverage of the fixed labels by `labels14` -/

/-- `w` is a corner of the triple `t`. -/
def IsCorner (w : Nat) (t : Labels) : Prop := t.1=w ∨ t.2.1=w ∨ t.2.2=w

/-- Every label of `seen` is a corner of some triple of `ls`. -/
def Covered (seen : List Nat) (ls : List Labels) : Prop := ∀ w, w∈seen → ∃ t, t∈ls ∧ IsCorner w t

theorem isCorner_rotate (w : Nat) (r : Turn) (t : Labels) (h : IsCorner w t) :
    IsCorner w (rotateLabels r t) := by
  cases r
  · exact h
  · simp only [IsCorner,rotateLabels] at h ⊢; omega
  · simp only [IsCorner,rotateLabels] at h ⊢; omega

theorem covered_step (seen : List Nat) (ls : List Labels) (a : Address) (out : List Labels)
    (hc : Covered seen ls) (hs : labelStep ls a=some out) : Covered (seen++[a.vertex]) out := by
  unfold labelStep at hs
  obtain ⟨t,ht,hs⟩ := Option.bind_eq_some_iff.mp hs
  split at hs
  next hrot =>
    cases Option.some.inj hs
    have hidx : a.facetIndex<ls.length := by
      obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp ht; exact h
    have hdecomp : ls=ls.take a.facetIndex++t::ls.drop (a.facetIndex+1) := by
      have h1 := List.take_append_drop a.facetIndex ls
      rw [List.drop_eq_getElem_cons hidx] at h1
      have h2 : ls[a.facetIndex]=t := by
        obtain ⟨_,h⟩ := List.getElem?_eq_some_iff.mp ht; exact h
      rw [h2] at h1
      exact h1.symm
    have hchild : ∀ w, IsCorner w a.parent → ∃ u, u∈children a.parent a.vertex ∧ IsCorner w u := by
      intro w hw
      simp only [IsCorner] at hw
      rcases hw with h|h|h
      · exact ⟨(a.parent.2.2,a.parent.1,a.vertex),by simp [children],by simp [IsCorner,h]⟩
      · exact ⟨(a.parent.1,a.parent.2.1,a.vertex),by simp [children],by simp [IsCorner,h]⟩
      · exact ⟨(a.parent.2.1,a.parent.2.2,a.vertex),by simp [children],by simp [IsCorner,h]⟩
    intro w hw
    simp only [List.mem_append,List.mem_singleton] at hw
    rcases hw with hw|rfl
    · obtain ⟨u,hu,hcu⟩ := hc w hw
      rw [hdecomp] at hu
      simp only [List.mem_append,List.mem_cons] at hu
      rcases hu with hu|rfl|hu
      · exact ⟨u,by simp [hu],hcu⟩
      · have hp : IsCorner w a.parent := by rw [← hrot]; exact isCorner_rotate w a.turn u hcu
        obtain ⟨u',hu',hc'⟩ := hchild w hp
        exact ⟨u',by simp [hu'],hc'⟩
      · exact ⟨u,by simp [hu],hcu⟩
    · exact ⟨(a.parent.2.1,a.parent.2.2,a.vertex),by simp [children],by simp [IsCorner]⟩
  next => simp at hs

theorem covered_run : ∀ (as : List Address) (seen : List Nat) (ls out : List Labels),
    Covered seen ls → labelRun ls as=some out → Covered (seen++as.map Address.vertex) out
  | [],seen,ls,out,hc,h => by
    cases Option.some.inj h
    simpa using hc
  | a::as,seen,ls,out,hc,h => by
    simp only [labelRun] at h
    obtain ⟨mid,hm,hr⟩ := Option.bind_eq_some_iff.mp h
    have h' := covered_run as (seen++[a.vertex]) mid out (covered_step seen ls a mid hc hm) hr
    simpa only [List.map_cons,List.append_assoc,List.singleton_append] using h'

theorem macro_covered : Covered macroVertices macroLabels := by
  have h : (macroVertices.all fun w => macroLabels.any fun t =>
      decide (t.1=w ∨ t.2.1=w ∨ t.2.2=w))=true := by decide
  intro w hw
  obtain ⟨t,ht,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h w hw)
  exact ⟨t,ht,(of_decide_eq_true hc : t.1=w ∨ t.2.1=w ∨ t.2.2=w)⟩

/-- **Every fixed label `w < 901` is a corner of some triple of `labels14`.** -/
theorem labels14_cover (w : Nat) (hw : w<901) :
    ∃ (i : Nat) (t : Labels), labels14[i]?=some t ∧ IsCorner w t := by
  have hc := covered_run (plan.map Recipe.address) macroVertices macroLabels labels14
    macro_covered plan_label_replay
  have hmem : w∈allVertexLabels := (SourceLabelAllocation.fixed_label_mem w).mpr hw
  have hmem' : w∈macroVertices++(plan.map Recipe.address).map Address.vertex := by
    rw [List.map_map]; exact hmem
  obtain ⟨t,ht,hct⟩ := hc w hmem'
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ht
  exact ⟨i,t,hi,hct⟩

end ConvexUnfolding.SectionI.Con.RefSem
