module

public import ConvexUnfolding.Nets.Heights.Reach
public import ConvexUnfolding.Nets.Heights.Bridges
public import ConvexUnfolding.Nets.Assembly.Trees

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# M3c(b),(c): (N1) holds on every retained hinge of X's propagated field

Module `ConvexUnfolding.Nets.Heights.Retained`,
namespace `ConvexUnfolding.SectionI.Ext`.

Proved (no hypotheses beyond those displayed):
* `forest_erase`: if the union-find run on a pair list succeeds (no cycle), removing one
  occurrence of a pair disconnects its ends (counting with X's `qf_count`, `minima_congr`);
* `PTree`, `propagate_ptree`: every face set by `propagate` is reached from the root by a
  well-founded chain of parent steps, each an (N1) step across a hinge of `sel`;
* `retained_agree` (generic): if no hinge of `sel` closes a cycle in the others
  (`SelForest sel`), every hinge of `sel` with both faces set carries (N1) in one direction;
* `sel_forest`: X's `selectedHinges` of a decoded state is a forest (decode test D7 and
  ASM's `selEdges_all`);
* **M3c(b)** `hinge_corners`: on a decoded state, the two labels of every retained hinge are
  corners, at two different positions, of both of its layout faces (ASM's `pyHinge_decoded`);
* `corner_dot_ne`: distinct corner positions of a nondegenerate triangle have distinct points;
* **M3c(c)** `x1_retained_fields`: with the footprint points (`FootprintAt P N`) and on a decoded
  state, for each of X1's three components and every retained hinge `(f, g, (a, b))` whose two
  faces are set, the fields of `f` and `g` agree at both hinge points `lP a`, `lP b`.
  `x1_retained_fields_valid` is the instance for `refP (Con.preliminary x)` of a valid word.

So the field agreement assertion of X's `x1Of` (the `sel.all` line) holds on every decoded state
for the faces that are set. -/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.Interface (W srcN)

/-! ## 1. Forest property of a successful union-find run -/

theorem reach_erase_iff (es : List (Nat × Nat)) (p : Nat × Nat) (hp : Reach (Adj (es.erase p)) p.1 p.2) (u v : Nat) :
    Reach (Adj (es.erase p)) u v ↔ Reach (Adj es) u v := by
  have hsy : ∀ {a b : Nat}, Reach (Adj (es.erase p)) a b → Reach (Adj (es.erase p)) b a :=
    fun h => reach_symm (adj_symm _) h
  constructor
  · exact reach_mono (fun x y h => by
      unfold Adj at h ⊢
      rcases h with h|h
      · exact Or.inl (List.mem_of_mem_erase h)
      · exact Or.inr (List.mem_of_mem_erase h))
  · intro h
    induction h with
    | refl => exact .refl
    | @step i j _ hij ih =>
      refine reach_trans ih ?_
      unfold Adj at hij
      rcases hij with h|h
      · by_cases he : (i,j)=p
        · subst he; exact hp
        · exact reach_single (Or.inl ((List.mem_erase_of_ne he).mpr h))
      · by_cases he : (j,i)=p
        · subst he; exact hsy hp
        · exact reach_single (Or.inr ((List.mem_erase_of_ne he).mpr h))

/-- **Forest property of a successful union-find run:** removing one occurrence of a pair
disconnects its two ends. -/
theorem forest_erase (n : Nat) (es : List (Nat × Nat)) (hes : ∀ p, p∈es → p.1<n ∧ p.2<n) (rep : List Nat)
    (h : ufRun (List.range n) es=some rep) (p : Nat × Nat) (hp : p∈es) :
    ¬ Reach (Adj (es.erase p)) p.1 p.2 := by
  intro hr
  have hnd : (List.range n).Nodup := List.nodup_range
  have hVl : ∀ v, v∈List.range n → v<n := fun v hv => List.mem_range.mp hv
  have hes1 : ∀ q, q∈es.erase p → q.1<n ∧ q.2<n := fun q hq => hes q (List.mem_of_mem_erase hq)
  have hV : ∀ (l : List (Nat × Nat)), (∀ q, q∈l → q.1<n ∧ q.2<n) → ∀ q, q∈l → q.1∈List.range n ∧ q.2∈List.range n :=
    fun l hl q hq => ⟨List.mem_range.mpr (hl q hq).1, List.mem_range.mpr (hl q hq).2⟩
  have c0 := qf_count n (List.range n) hnd hVl es [] (List.range n) (hV es hes) (J_init n)
  have c1 := qf_count n (List.range n) hnd hVl (es.erase p) [] (List.range n) (hV _ hes1) (J_init n)
  rw [minima_range n _ hVl, List.length_range] at c0 c1
  have hs0 : (qfRun (List.range n) es).2=0 := by
    rw [uf_qf] at h; split at h
    · assumption
    · simp at h
  have hl := List.length_erase_of_mem hp
  have J0 := qf_inv n es [] (List.range n) hes (J_init n)
  have J1 := qf_inv n (es.erase p) [] (List.range n) hes1 (J_init n)
  simp only [List.nil_append] at J0 J1
  have hm : minima (ufFind (qfRun (List.range n) (es.erase p)).1) (List.range n) =
      minima (ufFind (qfRun (List.range n) es).1) (List.range n) := by
    apply minima_congr
    intro u v hu hv
    rw [J1.2 u v (hVl u hu) (hVl v hv), J0.2 u v (hVl u hu) (hVl v hv)]
    exact reach_erase_iff es p hr u v
  rw [hm] at c1
  have : 0<es.length := List.length_pos_of_mem hp
  omega


/-! ## 2. Parent chains in `propagate` -/

section PT
variable (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : LayoutState)
variable (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat)

/-- Well-founded parent chains from the root: each step is an (N1) step across a hinge. -/
inductive PTree (fs : List (Option (Rat × Q2))) : Nat → Prop
  | base : PTree fs root
  | step {f g a b : Nat} {ff fg : Rat × Q2} : PTree fs f → (g,a,b)∈adjOf sel f →
      fs.getD f none=some ff → fs.getD g none=some fg → N1 P Hh N L f ff g fg (lP P N L a) (lP P N L b) →
      PTree fs g

theorem ptree_mono (fs fs' : List (Option (Rat × Q2)))
    (hm : ∀ g x, fs.getD g none=some x → fs'.getD g none=some x) (g : Nat)
    (h : PTree P Hh N L sel root fs g) : PTree P Hh N L sel root fs' g := by
  induction h with
  | base => exact .base
  | step _ ha hf hg hn ih => exact .step ih ha (hm _ _ hf) (hm _ _ hg) hn

/-- Every set face has a parent chain. -/
def TInv (fs : List (Option (Rat × Q2))) : Prop := ∀ g, (fs.getD g none).isSome → PTree P Hh N L sel root fs g

theorem stepWith_tinv (f : Nat) (ff : Rat × Q2) (acc : List (Option (Rat × Q2)) × List Nat)
    (gab : Nat × Nat × Nat) (hgab : gab∈adjOf sel f) (hT : TInv P Hh N L sel root acc.1)
    (hf : acc.1.getD f none=some ff) :
    TInv P Hh N L sel root (stepWith (fieldAt P Hh N L f ff) (capS P Hh N L) (lP P N L) acc gab).1 := by
  rw [stepWith_def']
  split
  · exact hT
  · rename_i hs
    have hfg : f≠gab.1 := by intro e; rw [←e,hf] at hs; simp at hs
    have hm : ∀ g x, acc.1.getD g none=some x → (acc.1.set gab.1 (some (dot2 (sub2 (sub2 (fieldAt P Hh N L f ff (lP P N L gab.2.2)) (fieldAt P Hh N L f ff (lP P N L gab.2.1))) (capS P Hh N L gab.1 (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1))))
          (J2 (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1)))/dot2 (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1)) (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1)),
        sub2 (sub2 (fieldAt P Hh N L f ff (lP P N L gab.2.1)) (capS P Hh N L gab.1 (lP P N L gab.2.1)))
          (scale2 (dot2 (sub2 (sub2 (fieldAt P Hh N L f ff (lP P N L gab.2.2)) (fieldAt P Hh N L f ff (lP P N L gab.2.1))) (capS P Hh N L gab.1 (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1))))
            (J2 (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1)))/dot2 (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1)) (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1)))
            (J2 (lP P N L gab.2.1)))))).getD g none=some x := by
      intro g x h
      rw [getD_set_opt]
      split
      · rename_i hc; obtain ⟨rfl,_⟩ := hc; rw [h] at hs; simp at hs
      · exact h
    intro g hg
    simp only [] at hg ⊢
    rw [getD_set_opt] at hg
    split at hg
    · rename_i hc
      obtain ⟨rfl,hlt⟩ := hc
      have hu := hinge_update (capG P Hh N L f) (capG P Hh N L gab.1) ff.1 ff.2
        (lP P N L gab.2.1) (lP P N L gab.2.2)
      refine PTree.step (f := f) (a := gab.2.1) (b := gab.2.2) (ff := ff) (fg := ?fg)
        (ptree_mono P Hh N L sel root _ _ hm f (hT f (by rw [hf]; rfl))) hgab (hm f ff hf) ?h1 ?h2
      case h1 => rw [getD_set_opt,ite_pos' _ _ ⟨rfl,hlt⟩]
      case h2 => exact ⟨hu.1,fun c1 c2 => (hu.2 c1 c2).1⟩
    · exact ptree_mono P Hh N L sel root _ _ hm g (hT g hg)

theorem fold_tinv (f : Nat) (ff : Rat × Q2) :
    ∀ (l : List (Nat × Nat × Nat)), (∀ gab, gab∈l → gab∈adjOf sel f) →
    ∀ acc : List (Option (Rat × Q2)) × List Nat, TInv P Hh N L sel root acc.1 → acc.1.getD f none=some ff →
      TInv P Hh N L sel root (l.foldl (stepWith (fieldAt P Hh N L f ff) (capS P Hh N L) (lP P N L)) acc).1
  | [], _, _, hT, _ => hT
  | gab::l, hl, acc, hT, hf => by
    simp only [List.foldl_cons]
    exact fold_tinv f ff l (fun g hg => hl g (by simp [hg])) _
      (stepWith_tinv P Hh N L sel root f ff acc gab (hl gab (by simp)) hT hf)
      (stepWith_mono _ _ _ acc gab f ff hf)

theorem propStep_tinv (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (st : List (Option (Rat × Q2)) × List Nat)
    (h : PInv P Hh N L sel root st ∧ TInv P Hh N L sel root st.1) :
    PInv P Hh N L sel root (propStep P Hh N L sel st) ∧ TInv P Hh N L sel root (propStep P Hh N L sel st).1 := by
  refine ⟨propStep_inv P Hh N L sel root hsel st h.1,?_⟩
  cases hs : st.2 with
  | nil => rw [propStep_nil P Hh N L sel st hs]; exact h.2
  | cons f rest =>
    rw [propStep_cons P Hh N L sel st f rest hs]
    have hf : (st.1.getD f none).isSome := h.1.2.2 f (by rw [hs]; simp)
    obtain ⟨ff,hff⟩ := Option.isSome_iff_exists.mp hf
    rw [hff]
    simp only [Option.getD_some]
    exact fold_tinv P Hh N L sel root f ff (adjOf sel f) (fun g hg => hg) (st.1,rest) h.2 hff

/-- **Every face set by `propagate` has a well-founded (N1) parent chain from the root.** -/
theorem propagate_ptree (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (hroot : root<1797) :
    TInv P Hh N L sel root (propagate P Hh N L sel root) := by
  have h0 : PInv P Hh N L sel root (((List.replicate 1797 none).set root (some (0, (0,0)))), [root]) ∧
      TInv P Hh N L sel root ((List.replicate 1797 none).set root (some (0, (0,0)))) := by
    refine ⟨⟨by rw [List.length_set,List.length_replicate],?_,?_⟩,?_⟩
    · intro g fg hg
      rw [getD_set_opt] at hg
      split at hg
      · rename_i hc; obtain ⟨rfl,_⟩ := hc
        simp only [Option.some.injEq] at hg
        exact Or.inl ⟨rfl,hg.symm⟩
      · rw [List.getD_eq_getElem?_getD,List.getElem?_replicate] at hg
        split at hg <;> simp at hg
    · intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      subst hg
      rw [getD_set_opt,ite_pos' _ _ ⟨rfl,by rw [List.length_replicate]; exact hroot⟩]; rfl
    · intro g hg
      rw [getD_set_opt] at hg
      split at hg
      · rename_i hc; obtain ⟨rfl,_⟩ := hc; exact .base
      · rw [List.getD_eq_getElem?_getD,List.getElem?_replicate] at hg
        split at hg <;> simp at hg
  exact (iterN_inv _ _ (propStep_tinv P Hh N L sel root hsel) 1798 _ h0).2

end PT

/-! ## 3. (N1) on every hinge of a forest -/

/-- The face pair of a hinge. -/
def hpr (h : Nat × Nat × (Nat × Nat)) : Nat × Nat := (h.1,h.2.1)

/-- No hinge of `sel` closes a cycle in the others. -/
def SelForest (sel : List (Nat × Nat × (Nat × Nat))) : Prop :=
  ∀ h0, h0∈sel → ¬ Reach (Adj ((sel.erase h0).map hpr)) h0.1 h0.2.1

theorem mem_adjOf (sel : List (Nat × Nat × (Nat × Nat))) (f g a b : Nat) (h : (g,a,b)∈adjOf sel f) :
    ∃ hh, hh∈sel ∧ hh.2.2=(a,b) ∧ ((hh.1=f ∧ hh.2.1=g) ∨ (hh.2.1=f ∧ hh.1=g)) := by
  unfold adjOf at h
  obtain ⟨hh,hm,hfm⟩ := List.mem_filterMap.mp h
  refine ⟨hh,hm,?_⟩
  split at hfm
  · rename_i e; simp only [Option.some.injEq,Prod.mk.injEq] at hfm
    obtain ⟨e1,e2,e3⟩ := hfm
    exact ⟨by rw [←e2,←e3],Or.inl ⟨e,e1⟩⟩
  · split at hfm
    · rename_i _ e; simp only [Option.some.injEq,Prod.mk.injEq] at hfm
      obtain ⟨e1,e2,e3⟩ := hfm
      exact ⟨by rw [←e2,←e3],Or.inr ⟨e,e1⟩⟩
    · cases hfm

/-- **Generic M3c(c):** on a forest, every hinge whose two faces are set carries (N1) in one
direction. -/
theorem retained_agree (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat) (fs : List (Option (Rat × Q2)))
    (hT : TInv P Hh N L sel root fs) (hF : SelForest sel) (h0 : Nat × Nat × (Nat × Nat)) (h0m : h0∈sel)
    (fu fw : Rat × Q2) (hu : fs.getD h0.1 none=some fu) (hw : fs.getD h0.2.1 none=some fw) :
    N1 P Hh N L h0.1 fu h0.2.1 fw (lP P N L h0.2.2.1) (lP P N L h0.2.2.2) ∨
      N1 P Hh N L h0.2.1 fw h0.1 fu (lP P N L h0.2.2.1) (lP P N L h0.2.2.2) := by
  let Ag := N1 P Hh N L h0.1 fu h0.2.1 fw (lP P N L h0.2.2.1) (lP P N L h0.2.2.2) ∨
      N1 P Hh N L h0.2.1 fw h0.1 fu (lP P N L h0.2.2.1) (lP P N L h0.2.2.2)
  have claim : ∀ g, PTree P Hh N L sel root fs g → Reach (Adj ((sel.erase h0).map hpr)) root g ∨ Ag := by
    intro g hg
    induction hg with
    | base => exact Or.inl .refl
    | @step f g a b ff fg _ ha hf hg' hn ih =>
      rcases ih with ih|ih
      · obtain ⟨hh,hhm,hlab,hor⟩ := mem_adjOf sel f g a b ha
        by_cases he : hh=h0
        · subst he
          right
          rcases hor with ⟨e1,e2⟩|⟨e1,e2⟩
          · left
            rw [e1] at hu; rw [e2] at hw
            have := Option.some.inj (hf.symm.trans hu); subst this
            have := Option.some.inj (hg'.symm.trans hw); subst this
            rw [e1,e2,hlab]; exact hn
          · right
            rw [e2] at hu; rw [e1] at hw
            have := Option.some.inj (hf.symm.trans hw); subst this
            have := Option.some.inj (hg'.symm.trans hu); subst this
            rw [e1,e2,hlab]; exact hn
        · left
          have hm : hpr hh∈(sel.erase h0).map hpr := List.mem_map_of_mem ((List.mem_erase_of_ne he).mpr hhm)
          refine .step ih ?_
          rcases hor with ⟨e1,e2⟩|⟨e1,e2⟩
          · left; unfold hpr at hm; rw [e1,e2] at hm; exact hm
          · right; unfold hpr at hm; rw [e1,e2] at hm; exact hm
      · exact Or.inr ih
  rcases claim _ (hT _ (by rw [hu]; rfl)) with r1|r1
  · rcases claim _ (hT _ (by rw [hw]; rfl)) with r2|r2
    · exact absurd (reach_trans (reach_symm (adj_symm _) r1) r2) (hF h0 h0m)
    · exact r2
  · exact r1

/-! ## 4. X's retained hinges form a forest on decoded states -/

theorem perm_map_erase {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (l : List α) (a : α) (ha : a∈l) :
    ((l.erase a).map f).Perm ((l.map f).erase (f a)) := by
  have h2 := (List.perm_cons_erase ha).map f
  have h3 := List.perm_cons_erase (List.mem_map_of_mem (f := f) ha)
  exact (h2.symm.trans h3).cons_inv

theorem decode_D7 (N : Nat) (e : List Bool) (hd : decode N e=true) :
    ∃ rep, ufRun (List.range 1797) (selEdges N e allV)=some rep := by
  have hV : ∀ q, allV q=true → q<1797 := by
    intro q h; simp only [allV, decide_eq_true_eq] at h; exact h
  have hes := X1H.sel_bounds N e allV hV
  unfold decode at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨_, h7⟩, _⟩ := hd
  simp only [beq_iff_eq] at h7
  rw [treeParts_eq_uf 1797 allV _ hes] at h7
  obtain ⟨parts,hp,_⟩ := Option.map_eq_some_iff.mp h7
  unfold ufTreeParts at hp
  obtain ⟨rep,hr,_⟩ := Option.map_eq_some_iff.mp hp
  exact ⟨rep,hr⟩

theorem selectedHinges_perm (N : Nat) (e : List Bool) (L : LayoutState) :
    ((selectedHinges N e L).map hpr).Perm (selEdges N e allV) := by
  rw [X1H.selEdges_all, X1H.selectedHinges_eq]
  have := (List.mergeSort_perm (((List.range 2697).filter (fun x => bit e x && !isPortB (E0 x))).map
      (fun x => ((I0 x).1, (I0 x).2, X1H.hingeLab N e L x))) (fun p q => lexLe p.2.2 q.2.2)).map hpr
  refine this.trans ?_
  rw [List.map_map]
  exact List.Perm.refl _

/-- **X's retained hinges of a decoded state form a forest** (decode test D7). -/
theorem sel_forest (N : Nat) (e : List Bool) (hd : decode N e=true) (L : LayoutState) :
    SelForest (selectedHinges N e L) := by
  intro h0 h0m hr
  obtain ⟨rep,hrep⟩ := decode_D7 N e hd
  have hV : ∀ q, allV q=true → q<1797 := by
    intro q h; simp only [allV, decide_eq_true_eq] at h; exact h
  have hes := X1H.sel_bounds N e allV hV
  have hperm := selectedHinges_perm N e L
  have hp0 : hpr h0∈selEdges N e allV := hperm.mem_iff.mp (List.mem_map_of_mem h0m)
  have hpe := (perm_map_erase hpr _ h0 h0m).trans (hperm.erase (hpr h0))
  apply forest_erase 1797 (selEdges N e allV) (fun p hp => ⟨(hes p hp).1,(hes p hp).2.1⟩) rep hrep (hpr h0) hp0
  exact reach_mono (fun u v h => by
    unfold Adj at h ⊢
    rcases h with h|h
    · exact Or.inl (hpe.mem_iff.mp h)
    · exact Or.inr (hpe.mem_iff.mp h)) hr

/-! ## 5. M3c(b): the hinge labels are corners of both layout faces -/

theorem incidFrom_mem (p : Nat × Nat) : ∀ (k : Nat) (fs : List Tri) (q : Nat), q∈incidFrom p k fs →
    k≤q ∧ hasEdge (fs.getD (q-k) (0,0,0)) p=true
  | _, [], _, h => by simp [incidFrom] at h
  | k, t::fs, q, h => by
    unfold incidFrom at h
    split at h
    · rename_i ht
      simp only [List.mem_cons] at h
      rcases h with rfl|h
      · exact ⟨Nat.le_refl _,by simp only [Nat.sub_self,List.getD_cons_zero]; exact ht⟩
      · have := incidFrom_mem p (k+1) fs q h
        refine ⟨by omega,?_⟩
        rw [show q-k=(q-(k+1))+1 by omega,List.getD_cons_succ]; exact this.2
    · have := incidFrom_mem p (k+1) fs q h
      refine ⟨by omega,?_⟩
      rw [show q-k=(q-(k+1))+1 by omega,List.getD_cons_succ]; exact this.2

theorem incid_mem (fs : List Tri) (p : Nat × Nat) (q : Nat) (h : q∈incid fs p) :
    hasEdge (fs.getD q (0,0,0)) p=true := by
  have := (incidFrom_mem p 0 fs q h).2
  rw [Nat.sub_zero] at this; exact this

theorem edgeOf_cases (a b : Nat) : ((edgeOf a b).1=a ∧ (edgeOf a b).2=b) ∨ ((edgeOf a b).1=b ∧ (edgeOf a b).2=a) := by
  unfold edgeOf
  by_cases h : a≤b
  · left; simp only []; omega
  · right; simp only []; omega

theorem hasEdge_corner (t : Tri) (p : Nat × Nat) (h : hasEdge t p=true) :
    ∃ i j, i<3 ∧ j<3 ∧ i≠j ∧ corner t i=p.1 ∧ corner t j=p.2 := by
  unfold hasEdge at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h|h)|h
  · rcases edgeOf_cases t.1 t.2.1 with ⟨e1,e2⟩|⟨e1,e2⟩
    · exact ⟨0,1,by omega,by omega,by omega,by rw [h,e1]; rfl,by rw [h,e2]; rfl⟩
    · exact ⟨1,0,by omega,by omega,by omega,by rw [h,e1]; rfl,by rw [h,e2]; rfl⟩
  · rcases edgeOf_cases t.2.1 t.2.2 with ⟨e1,e2⟩|⟨e1,e2⟩
    · exact ⟨1,2,by omega,by omega,by omega,by rw [h,e1]; rfl,by rw [h,e2]; rfl⟩
    · exact ⟨2,1,by omega,by omega,by omega,by rw [h,e1]; rfl,by rw [h,e2]; rfl⟩
  · rcases edgeOf_cases t.1 t.2.2 with ⟨e1,e2⟩|⟨e1,e2⟩
    · exact ⟨0,2,by omega,by omega,by omega,by rw [h,e1]; rfl,by rw [h,e2]; rfl⟩
    · exact ⟨2,0,by omega,by omega,by omega,by rw [h,e1]; rfl,by rw [h,e2]; rfl⟩

theorem mem_selectedHinges (N : Nat) (e : List Bool) (L : LayoutState) (h : Nat × Nat × (Nat × Nat))
    (hm : h∈selectedHinges N e L) :
    ∃ x, x<2697 ∧ bit e x=true ∧ isPortB (E0 x)=false ∧ h=((I0 x).1,(I0 x).2,X1H.hingeLab N e L x) := by
  rw [X1H.selectedHinges_eq] at hm
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hm)
  have hx' := List.mem_filter.mp hx
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at hx'
  exact ⟨x,List.mem_range.mp hx'.1,hx'.2.1,hx'.2.2,rfl⟩

/-- **M3c(b): the two labels of a retained hinge are corners, at two different positions, of
both of its layout faces** (decoded states, any points). -/
theorem hinge_corners (P : Nat → Q2) (N : Nat) (e : List Bool) (hd : decode N e=true)
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈selectedHinges N e (layoutOf P N e)) :
    (∃ i j, i<3 ∧ j<3 ∧ i≠j ∧ corner (lface (layoutOf P N e) h.1) i=h.2.2.1 ∧
      corner (lface (layoutOf P N e) h.1) j=h.2.2.2) ∧
    (∃ i j, i<3 ∧ j<3 ∧ i≠j ∧ corner (lface (layoutOf P N e) h.2.1) i=h.2.2.1 ∧
      corner (lface (layoutOf P N e) h.2.1) j=h.2.2.2) := by
  obtain ⟨x,hx,hb,hnp,rfl⟩ := mem_selectedHinges N e _ h hm
  have hi := (X1H.pyHinge_decoded P N e hd x hx hb hnp).1
  have h1 : (I0 x).1∈incid (layoutOf P N e).2.1 (X1H.hingeLab N e (layoutOf P N e) x) := by rw [hi]; simp
  have h2 : (I0 x).2∈incid (layoutOf P N e).2.1 (X1H.hingeLab N e (layoutOf P N e) x) := by rw [hi]; simp
  exact ⟨hasEdge_corner _ _ (incid_mem _ _ _ h1),hasEdge_corner _ _ (incid_mem _ _ _ h2)⟩

theorem corner_at0 (t : Tri) : corner t 0=t.1 := rfl
theorem corner_at1 (t : Tri) : corner t 1=t.2.1 := rfl
theorem corner_at2 (t : Tri) : corner t 2=t.2.2 := rfl

/-- Distinct corner positions of a nondegenerate triangle have distinct points. -/
theorem corner_dot_ne (pt : Nat → Q2) (t : Tri)
    (hdet : det2 (sub2 (pt t.2.1) (pt t.1)) (sub2 (pt t.2.2) (pt t.1))≠0)
    (i j : Nat) (hi : i<3) (hj : j<3) (hij : i≠j) :
    dot2 (sub2 (pt (corner t j)) (pt (corner t i))) (sub2 (pt (corner t j)) (pt (corner t i)))≠0 := by
  apply dot2_self_ne_zero
  intro h0
  have he := sub2_eq_zero _ _ h0
  apply hdet
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
  first
  | exact absurd rfl hij
  | (simp only [corner_at0,corner_at1,corner_at2] at he
     rw [he]
     simp only [det2_def,sub2_def]
     grind)

/-! ## 6. M3c(c): the fields agree on every retained hinge -/

theorem layout_det_ne (P : Nat → Q2) (N : Nat) (e : List Bool) (hP : FootprintAt P N) (hd : decode N e=true)
    (q : Nat) (hq : q<1797) :
    det2 (sub2 (lP P N (layoutOf P N e) (lface (layoutOf P N e) q).2.1) (lP P N (layoutOf P N e) (lface (layoutOf P N e) q).1))
      (sub2 (lP P N (layoutOf P N e) (lface (layoutOf P N e) q).2.2) (lP P N (layoutOf P N e) (lface (layoutOf P N e) q).1))≠0 := by
  intro h0
  have := layout_det_pos P N e hP hd q hq
  change 0<det2 (sub2 (lP P N (layoutOf P N e) (lface (layoutOf P N e) q).2.1) (lP P N (layoutOf P N e) (lface (layoutOf P N e) q).1))
      (sub2 (lP P N (layoutOf P N e) (lface (layoutOf P N e) q).2.2) (lP P N (layoutOf P N e) (lface (layoutOf P N e) q).1)) at this
  rw [h0] at this; exact Rat.lt_irrefl this

/-- **M3c(c): on a decoded state with the footprint points, for each of X1's three components,
the fields of the two faces of every retained hinge whose faces are both set agree at both hinge
points.** -/
theorem x1_retained_fields (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true) (i : Nat)
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈selectedHinges N e (layoutOf P N e)) (fu fw : Rat × Q2)
    (hu : (propagate P Hh N (layoutOf P N e) (selectedHinges N e (layoutOf P N e))
      (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0)).getD h.1 none=some fu)
    (hw : (propagate P Hh N (layoutOf P N e) (selectedHinges N e (layoutOf P N e))
      (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0)).getD h.2.1 none=some fw) :
    fieldAt P Hh N (layoutOf P N e) h.2.1 fw (lP P N (layoutOf P N e) h.2.2.1) =
        fieldAt P Hh N (layoutOf P N e) h.1 fu (lP P N (layoutOf P N e) h.2.2.1) ∧
      fieldAt P Hh N (layoutOf P N e) h.2.1 fw (lP P N (layoutOf P N e) h.2.2.2) =
        fieldAt P Hh N (layoutOf P N e) h.1 fu (lP P N (layoutOf P N e) h.2.2.2) := by
  have hsel := selectedHinges_faces N e (layoutOf P N e)
  have hT := propagate_ptree P Hh N (layoutOf P N e) _ _ hsel (port_root_lt i)
  have hA := retained_agree P Hh N (layoutOf P N e) _ _ _ hT (sel_forest N e hd _) h hm fu fw hu hw
  obtain ⟨⟨i1,j1,hi1,hj1,hij1,c1,d1⟩,⟨i2,j2,hi2,hj2,_,c2,d2⟩⟩ := hinge_corners P N e hd h hm
  have hq := hsel h hm
  have hne := corner_dot_ne (lP P N (layoutOf P N e)) (lface (layoutOf P N e) h.1)
    (layout_det_ne P N e hP hd _ hq.1) i1 j1 hi1 hj1 hij1
  rw [c1,d1] at hne
  rcases hA with hn|hn
  · have := n1_of_common P Hh N (layoutOf P N e) h.1 h.2.1 fu fw i1 j1 i2 j2 hi1 hj1 hi2 hj2
      (layout_det_ne P N e hP hd _ hq.1) (layout_det_ne P N e hP hd _ hq.2) (c1.trans c2.symm) (d1.trans d2.symm)
      (by rw [c1,d1]; exact hn) (by rw [c1,d1]; exact hne)
    rw [c1,d1] at this; exact this
  · have := n1_of_common P Hh N (layoutOf P N e) h.2.1 h.1 fw fu i2 j2 i1 j1 hi2 hj2 hi1 hj1
      (layout_det_ne P N e hP hd _ hq.2) (layout_det_ne P N e hP hd _ hq.1) (c2.trans c1.symm) (d2.trans d1.symm)
      (by rw [c2,d2]; exact hn) (by rw [c2,d2]; exact hne)
    rw [c2,d2] at this; exact ⟨this.1.symm,this.2.symm⟩

/-- **The instance for the preliminary reference of a valid word** (footprint from REF). -/
theorem x1_retained_fields_valid (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (ho : Con.preliminary x=some o) (Hh : Nat → Rat)
    (e : List Bool) (hd : decode (srcN x) e=true) (i : Nat)
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈selectedHinges (srcN x) e (layoutOf (refP o) (srcN x) e)) (fu fw : Rat × Q2)
    (hu : (propagate (refP o) Hh (srcN x) (layoutOf (refP o) (srcN x) e) (selectedHinges (srcN x) e (layoutOf (refP o) (srcN x) e))
      (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0)).getD h.1 none=some fu)
    (hw : (propagate (refP o) Hh (srcN x) (layoutOf (refP o) (srcN x) e) (selectedHinges (srcN x) e (layoutOf (refP o) (srcN x) e))
      (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0)).getD h.2.1 none=some fw) :
    fieldAt (refP o) Hh (srcN x) (layoutOf (refP o) (srcN x) e) h.2.1 fw (lP (refP o) (srcN x) (layoutOf (refP o) (srcN x) e) h.2.2.1) =
        fieldAt (refP o) Hh (srcN x) (layoutOf (refP o) (srcN x) e) h.1 fu (lP (refP o) (srcN x) (layoutOf (refP o) (srcN x) e) h.2.2.1) ∧
      fieldAt (refP o) Hh (srcN x) (layoutOf (refP o) (srcN x) e) h.2.1 fw (lP (refP o) (srcN x) (layoutOf (refP o) (srcN x) e) h.2.2.2) =
        fieldAt (refP o) Hh (srcN x) (layoutOf (refP o) (srcN x) e) h.1 fu (lP (refP o) (srcN x) (layoutOf (refP o) (srcN x) e) h.2.2.2) :=
  x1_retained_fields (refP o) Hh (srcN x) e (footprintVtab x src hx o ho) hd i h hm fu fw hu hw

end ConvexUnfolding.SectionI.Ext
