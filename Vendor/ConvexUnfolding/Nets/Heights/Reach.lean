module

public import ConvexUnfolding.Nets.Heights.Propagation

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# M3c(a): X's `propagate` reaches the whole component of its root

Module `ConvexUnfolding.Nets.Heights.Reach`,
namespace `ConvexUnfolding.SectionI.Ext`.

Proved (no hypotheses beyond those displayed):
* `propStep_measure`: one pop of a non-empty stack lowers `#unset faces + stack length` by one
  (every push sets a new face `< 1797`);
* `iterN_stack_nil`: hence the stack is empty after `#unset + stack length` pops, and the
  remaining iterations are idle (`propStep_nil`);
* `propStep_closed`: the invariant "every set face that is not on the stack has every
  `adjOf sel` neighbour set" is preserved;
* **`propagate_closed`**: in `propagate P Hh N L sel root` (1798 pops, so the stack is empty)
  the root is set and the set faces are closed under `adjOf sel`;
* **`propagate_reach`**: every face `SelReach sel root`-reachable from the root (along hinges
  of `sel`) is set; `x1_layout_reach` is the instance for X1's three components.

Combined with `propagate_parented` (`ConvexUnfolding.Nets.Heights.Propagation`): every face of the root's component
carries a field, and every face other than the root solves (N1) with a set parent.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

/-- Number of unset entries. -/
def cntNone {α : Type} (l : List (Option α)) : Nat := l.countP (fun o => o.isNone)

theorem cntNone_set {α : Type} (l : List (Option α)) (i : Nat) (v : α) (hi : i<l.length)
    (h : l.getD i none=none) : cntNone (l.set i (some v))=cntNone l-1 := by
  unfold cntNone
  rw [List.countP_set hi]
  have h' : l[i]=none := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at h; exact h
  rw [h']
  simp only [Option.isNone_none,Option.isNone_some,↓reduceIte,Bool.false_eq_true]
  omega

theorem cntNone_pos {α : Type} (l : List (Option α)) (i : Nat) (hi : i<l.length)
    (h : l.getD i none=none) : 0<cntNone l := by
  have h' : l[i]=none := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at h; exact h
  exact List.countP_pos_iff.mpr ⟨l[i],List.getElem_mem hi,by rw [h']; rfl⟩

/-- The termination measure: unset faces plus stack length. -/
def pmeas (st : List (Option (Rat × Q2)) × List Nat) : Nat := cntNone st.1+st.2.length

theorem stepWith_facts (uf : Q2 → Q2) (cs : Nat → Q2 → Q2) (lp : Nat → Q2)
    (acc : List (Option (Rat × Q2)) × List Nat) (gab : Nat × Nat × Nat) (hl : acc.1.length=1797)
    (hg : gab.1<1797) :
    let r := stepWith uf cs lp acc gab
    r.1.length=1797 ∧ pmeas r=pmeas acc ∧ (r.1.getD gab.1 none).isSome ∧
    (∀ g, (r.1.getD g none).isSome → (acc.1.getD g none).isSome ∨ g∈r.2) ∧ (∀ g, g∈acc.2 → g∈r.2) := by
  simp only []
  rw [stepWith_def']
  split
  · rename_i hs
    exact ⟨hl,rfl,hs,fun g h => Or.inl h,fun g h => h⟩
  · rename_i hs
    have hn : acc.1.getD gab.1 none=none := by
      cases h : acc.1.getD gab.1 none with
      | none => rfl
      | some _ => rw [h] at hs; simp at hs
    refine ⟨by rw [List.length_set]; exact hl,?_,?_,?_,?_⟩
    · unfold pmeas
      rw [cntNone_set acc.1 gab.1 _ (by rw [hl]; exact hg) hn]
      have := cntNone_pos acc.1 gab.1 (by rw [hl]; exact hg) hn
      simp only [List.length_cons]
      omega
    · rw [getD_set_opt,ite_pos' _ _ ⟨rfl,by rw [hl]; exact hg⟩]; rfl
    · intro g h
      rw [getD_set_opt] at h
      split at h
      · rename_i hc; exact Or.inr (by rw [←hc.1]; simp)
      · exact Or.inl h
    · intro g h; exact List.mem_cons_of_mem _ h

theorem fold_facts (uf : Q2 → Q2) (cs : Nat → Q2 → Q2) (lp : Nat → Q2) :
    ∀ (l : List (Nat × Nat × Nat)), (∀ gab, gab∈l → gab.1<1797) →
    ∀ acc : List (Option (Rat × Q2)) × List Nat, acc.1.length=1797 →
    let r := l.foldl (stepWith uf cs lp) acc
    r.1.length=1797 ∧ pmeas r=pmeas acc ∧ (∀ gab, gab∈l → (r.1.getD gab.1 none).isSome) ∧
    (∀ g, (r.1.getD g none).isSome → (acc.1.getD g none).isSome ∨ g∈r.2) ∧ (∀ g, g∈acc.2 → g∈r.2) ∧
    (∀ g x, acc.1.getD g none=some x → r.1.getD g none=some x)
  | [], _, acc, hl => ⟨hl,rfl,fun _ h => by simp at h,fun g h => Or.inl h,fun g h => h,fun _ _ h => h⟩
  | gab::l, hb, acc, hl => by
    simp only [List.foldl_cons]
    have hs := stepWith_facts uf cs lp acc gab hl (hb gab (by simp))
    have ih := fold_facts uf cs lp l (fun g h => hb g (by simp [h])) _ hs.1
    obtain ⟨i1,i2,i3,i4,i5,i6⟩ := ih
    refine ⟨i1,i2.trans hs.2.1,?_,?_,fun g h => i5 g (hs.2.2.2.2 g h),?_⟩
    · intro g' hg'
      simp only [List.mem_cons] at hg'
      rcases hg' with rfl|hg'
      · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hs.2.2.1
        rw [i6 _ x hx]; rfl
      · exact i3 g' hg'
    · intro g h
      rcases i4 g h with h1|h1
      · rcases hs.2.2.2.1 g h1 with h2|h2
        · exact Or.inl h2
        · exact Or.inr (i5 g h2)
      · exact Or.inr h1
    · intro g x h
      exact i6 g x (stepWith_mono _ _ _ acc gab g x h)

section Reach
variable (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : LayoutState)
variable (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat)

theorem adjOf_lt (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (f : Nat) :
    ∀ gab, gab∈adjOf sel f → gab.1<1797 := by
  intro gab hgab
  unfold adjOf at hgab
  obtain ⟨h,hh,hfm⟩ := List.mem_filterMap.mp hgab
  have := hsel h hh
  split at hfm
  · cases hfm; exact this.2
  · split at hfm
    · cases hfm; exact this.1
    · cases hfm

theorem propStep_length (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (st : List (Option (Rat × Q2)) × List Nat)
    (hl : st.1.length=1797) : (propStep P Hh N L sel st).1.length=1797 := by
  cases hs : st.2 with
  | nil => rw [propStep_nil P Hh N L sel st hs]; exact hl
  | cons f rest =>
    rw [propStep_cons P Hh N L sel st f rest hs]
    exact (fold_facts _ _ _ (adjOf sel f) (adjOf_lt sel hsel f) (st.1,rest) hl).1

theorem propStep_mono (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (st : List (Option (Rat × Q2)) × List Nat)
    (hl : st.1.length=1797) (g : Nat) (x : Rat × Q2) (h : st.1.getD g none=some x) :
    (propStep P Hh N L sel st).1.getD g none=some x := by
  cases hs : st.2 with
  | nil => rw [propStep_nil P Hh N L sel st hs]; exact h
  | cons f rest =>
    rw [propStep_cons P Hh N L sel st f rest hs]
    exact (fold_facts _ _ _ (adjOf sel f) (adjOf_lt sel hsel f) (st.1,rest) hl).2.2.2.2.2 g x h

/-- One pop of a non-empty stack lowers the measure by one. -/
theorem propStep_measure (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (st : List (Option (Rat × Q2)) × List Nat)
    (hl : st.1.length=1797) (f : Nat) (rest : List Nat) (hs : st.2=f::rest) :
    pmeas (propStep P Hh N L sel st)+1=pmeas st := by
  rw [propStep_cons P Hh N L sel st f rest hs]
  have := (fold_facts (fieldAt P Hh N L f ((st.1.getD f none).getD (0,(0,0))))
    (capS P Hh N L) (lP P N L) (adjOf sel f) (adjOf_lt sel hsel f) (st.1,rest) hl).2.1
  rw [this]
  unfold pmeas
  rw [hs]
  simp only [List.length_cons]
  omega

theorem iterN_idle (st : List (Option (Rat × Q2)) × List Nat) (hs : st.2=[]) :
    ∀ k, iterN (propStep P Hh N L sel) k st=st
  | 0 => rfl
  | k+1 => by
    show iterN (propStep P Hh N L sel) k (propStep P Hh N L sel st)=st
    rw [propStep_nil P Hh N L sel st hs]; exact iterN_idle st hs k

theorem iterN_length (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) :
    ∀ k (st : List (Option (Rat × Q2)) × List Nat), st.1.length=1797 →
      (iterN (propStep P Hh N L sel) k st).1.length=1797
  | 0, _, hl => hl
  | k+1, st, hl => iterN_length hsel k _ (propStep_length P Hh N L sel hsel st hl)

theorem iterN_mono (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) :
    ∀ k (st : List (Option (Rat × Q2)) × List Nat), st.1.length=1797 → ∀ g x, st.1.getD g none=some x →
      (iterN (propStep P Hh N L sel) k st).1.getD g none=some x
  | 0, _, _, _, _, h => h
  | k+1, st, hl, g, x, h =>
    iterN_mono hsel k _ (propStep_length P Hh N L sel hsel st hl) g x (propStep_mono P Hh N L sel hsel st hl g x h)

/-- **The stack is empty after `pmeas` pops.** -/
theorem iterN_stack_nil (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) :
    ∀ n (st : List (Option (Rat × Q2)) × List Nat), st.1.length=1797 → pmeas st≤n →
      (iterN (propStep P Hh N L sel) n st).2=[]
  | 0, st, _, hm => by
    show st.2=[]
    unfold pmeas at hm
    exact List.eq_nil_of_length_eq_zero (by omega)
  | n+1, st, hl, hm => by
    cases hs : st.2 with
    | nil => rw [iterN_idle P Hh N L sel st hs]; exact hs
    | cons f rest =>
      show (iterN (propStep P Hh N L sel) n (propStep P Hh N L sel st)).2=[]
      have := propStep_measure P Hh N L sel hsel st hl f rest hs
      exact iterN_stack_nil hsel n _ (propStep_length P Hh N L sel hsel st hl) (by omega)

/-- Closure invariant: a set face off the stack has all its neighbours set. -/
def Closed (st : List (Option (Rat × Q2)) × List Nat) : Prop :=
  ∀ f, (st.1.getD f none).isSome → f∉st.2 → ∀ gab, gab∈adjOf sel f → (st.1.getD gab.1 none).isSome

theorem propStep_closed (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (st : List (Option (Rat × Q2)) × List Nat)
    (hl : st.1.length=1797) (hc : Closed sel st) : Closed sel (propStep P Hh N L sel st) := by
  cases hs : st.2 with
  | nil => rw [propStep_nil P Hh N L sel st hs]; exact hc
  | cons f rest =>
    rw [propStep_cons P Hh N L sel st f rest hs]
    obtain ⟨_,_,i3,i4,i5,i6⟩ := fold_facts (fieldAt P Hh N L f ((st.1.getD f none).getD (0,(0,0))))
      (capS P Hh N L) (lP P N L) (adjOf sel f) (adjOf_lt sel hsel f) (st.1,rest) hl
    intro f' hf' hns gab hgab
    rcases i4 f' hf' with h1|h1
    · by_cases he : f'=f
      · subst he; exact i3 gab hgab
      · have hn : f'∉st.2 := by
          rw [hs]; intro hm
          simp only [List.mem_cons] at hm
          rcases hm with hm|hm
          · exact he hm
          · exact hns (i5 f' hm)
        have := hc f' h1 hn gab hgab
        obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp this
        rw [i6 _ x hx]; rfl
    · exact absurd h1 hns

theorem iterN_closed (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) :
    ∀ k (st : List (Option (Rat × Q2)) × List Nat), st.1.length=1797 → Closed sel st →
      Closed sel (iterN (propStep P Hh N L sel) k st)
  | 0, _, _, hc => hc
  | k+1, st, hl, hc =>
    iterN_closed hsel k _ (propStep_length P Hh N L sel hsel st hl) (propStep_closed P Hh N L sel hsel st hl hc)

theorem init_facts (hroot : root<1797) :
    let st : List (Option (Rat × Q2)) × List Nat := ((List.replicate 1797 none).set root (some (0,(0,0))), [root])
    st.1.length=1797 ∧ pmeas st=1797 ∧ Closed sel st ∧ st.1.getD root none=some (0,(0,0)) := by
  simp only []
  have hl : ((List.replicate 1797 (none : Option (Rat × Q2))).set root (some (0,(0,0)))).length=1797 := by
    rw [List.length_set,List.length_replicate]
  refine ⟨hl,?_,?_,?_⟩
  · unfold pmeas
    rw [cntNone_set (List.replicate 1797 (none : Option (Rat × Q2))) root (0,(0,0))
      (by rw [List.length_replicate]; exact hroot)
      (by rw [List.getD_eq_getElem?_getD,List.getElem?_replicate]; split <;> rfl)]
    have h2 : cntNone (List.replicate 1797 (none : Option (Rat × Q2)))=1797 := by
      unfold cntNone; rw [List.countP_replicate]; rfl
    rw [h2]
    rfl
  · intro f hf hn
    rw [getD_set_opt] at hf
    split at hf
    · rename_i hc; exact absurd (by rw [hc.1]; simp) hn
    · rw [List.getD_eq_getElem?_getD,List.getElem?_replicate] at hf
      split at hf <;> simp at hf
  · rw [getD_set_opt,ite_pos' _ _ ⟨rfl,by rw [List.length_replicate]; exact hroot⟩]

/-- **M3c(a): after the 1798 pops of `propagate` the root is set and the set faces are closed
under `adjOf sel`.** -/
theorem propagate_closed (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (hroot : root<1797) :
    (propagate P Hh N L sel root).getD root none=some (0,(0,0)) ∧
    ∀ f, ((propagate P Hh N L sel root).getD f none).isSome →
      ∀ gab, gab∈adjOf sel f → ((propagate P Hh N L sel root).getD gab.1 none).isSome := by
  obtain ⟨hl,hm,hc,hr⟩ := init_facts sel root hroot
  have hnil := iterN_stack_nil P Hh N L sel hsel 1798 _ hl (by omega)
  have hcl := iterN_closed P Hh N L sel hsel 1798 _ hl hc
  refine ⟨iterN_mono P Hh N L sel hsel 1798 _ hl _ _ hr,?_⟩
  intro f hf gab hgab
  exact hcl f hf (by rw [hnil]; simp) gab hgab

end Reach

/-- Faces reachable from `root` along hinges of `sel`. -/
inductive SelReach (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat) : Nat → Prop
  | root : SelReach sel root root
  | step {f g a b : Nat} : SelReach sel root f → (g,a,b)∈adjOf sel f → SelReach sel root g

theorem selReach_closed (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat) (S : Nat → Prop) (h0 : S root)
    (hS : ∀ f, S f → ∀ gab, gab∈adjOf sel f → S gab.1) (g : Nat) (hg : SelReach sel root g) : S g := by
  induction hg with
  | root => exact h0
  | step _ ha ih => exact hS _ ih _ ha

/-- **M3c(a): every face reachable from the root along `sel` is set by `propagate`.** -/
theorem propagate_reach (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat)
    (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (hroot : root<1797) (g : Nat) (hg : SelReach sel root g) :
    ((propagate P Hh N L sel root).getD g none).isSome := by
  obtain ⟨hr,hc⟩ := propagate_closed P Hh N L sel root hsel hroot
  exact selReach_closed sel root (fun f => ((propagate P Hh N L sel root).getD f none).isSome)
    (Option.isSome_iff_exists.mpr ⟨(0,(0,0)),hr⟩) hc g hg

/-- The instance for the three components of X1 (any points, heights, state). -/
theorem x1_layout_reach (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (e : List Bool) (i : Nat) (g : Nat)
    (hg : SelReach (selectedHinges N e (layoutOf P N e)) (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0) g) :
    ((propagate P Hh N (layoutOf P N e) (selectedHinges N e (layoutOf P N e))
      (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0)).getD g none).isSome :=
  propagate_reach P Hh N _ _ _ (selectedHinges_faces N e _) (port_root_lt i) g hg

end ConvexUnfolding.SectionI.Ext
