module

public import ConvexUnfolding.Nets.Heights.Congruence
public import ConvexUnfolding.Nets.Heights.Transition

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# M3c (first part): every face set by X's `propagate` solves (N1) with the face that set it

Module `ConvexUnfolding.Nets.Heights.Propagation`,
namespace `ConvexUnfolding.SectionI.Ext`.

`N1 f ff g fg pa pb` says: the field of face `g` (`fieldAt g fg`) equals that of face `f` at the
hinge point `pa`, and also at `pb` as soon as the two layout gradients are compatible along the
hinge (`(G_f − G_g)·(pb − pa) = 0`) and the hinge is not degenerate (`|pb − pa|² ≠ 0`).

Proved (no hypotheses beyond those displayed):

* `propStep_inv`, **`propagate_parented`**: if every hinge of `sel` joins faces `< 1797` and the
  root is `< 1797`, then in `propagate P Hh N L sel root` every face that is set is the root (with
  the zero field) or has a *parent*: a face `f`, also set, with `(g, a, b) ∈ adjOf sel f` and
  `N1 f (field f) g (field g) (lP a) (lP b)`. Set entries are never overwritten
  (`stepWith_mono`); the stack only holds set faces.
* `selectedHinges_faces`: X's `selectedHinges` satisfies the face bound.
* `x1_layout_parented`: the instance for the three components of X1 (state `e`, any `P`, `Hh`).
* With M3b, the compatibility premise of `N1` holds whenever `a`, `b` are common corners of the
  two layout faces (`hinge_compatible` + `layout_det_pos`); `n1_of_common` packages this.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

section Fields
variable (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : LayoutState)

/-- (N1) across the hinge `(pa, pb)` from face `f` (field `ff`) to face `g` (field `fg`). -/
def N1 (f : Nat) (ff : Rat × Q2) (g : Nat) (fg : Rat × Q2) (pa pb : Q2) : Prop :=
  fieldAt P Hh N L g fg pa=fieldAt P Hh N L f ff pa ∧
  (dot2 (sub2 (capG P Hh N L f) (capG P Hh N L g)) (sub2 pb pa)=0 → dot2 (sub2 pb pa) (sub2 pb pa)≠0 →
    fieldAt P Hh N L g fg pb=fieldAt P Hh N L f ff pb)

/-- Every set face is the root or has a set parent across an adjacent hinge, with (N1). -/
def Parented (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat) (fs : List (Option (Rat × Q2))) : Prop :=
  ∀ g fg, fs.getD g none=some fg → (g=root ∧ fg=(0,(0,0))) ∨
    ∃ f ff a b, (g,a,b)∈adjOf sel f ∧ fs.getD f none=some ff ∧ N1 P Hh N L f ff g fg (lP P N L a) (lP P N L b)

end Fields

theorem ite_neg' {α : Type} {c : Prop} [Decidable c] (a b : α) (h : ¬c) : (if c then a else b)=b := by
  simp [h]

theorem ite_pos' {α : Type} {c : Prop} [Decidable c] (a b : α) (h : c) : (if c then a else b)=a := by
  simp [h]

theorem getD_set_opt {α : Type} (l : List (Option α)) (i j : Nat) (v : Option α) :
    (l.set i v).getD j none=if i=j ∧ j<l.length then v else l.getD j none := by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_set]
  by_cases h : i=j
  · subst h
    by_cases hl : i<l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

theorem stepWith_def' (uf : Q2 → Q2) (cs : Nat → Q2 → Q2) (lp : Nat → Q2)
    (acc : List (Option (Rat × Q2)) × List Nat) (gab : Nat × Nat × Nat) :
    stepWith uf cs lp acc gab=if (acc.1.getD gab.1 none).isSome then acc else
      ((acc.1.set gab.1 (some (dot2 (sub2 (sub2 (uf (lp gab.2.2)) (uf (lp gab.2.1))) (cs gab.1 (sub2 (lp gab.2.2) (lp gab.2.1))))
          (J2 (sub2 (lp gab.2.2) (lp gab.2.1)))/dot2 (sub2 (lp gab.2.2) (lp gab.2.1)) (sub2 (lp gab.2.2) (lp gab.2.1)),
        sub2 (sub2 (uf (lp gab.2.1)) (cs gab.1 (lp gab.2.1)))
          (scale2 (dot2 (sub2 (sub2 (uf (lp gab.2.2)) (uf (lp gab.2.1))) (cs gab.1 (sub2 (lp gab.2.2) (lp gab.2.1))))
            (J2 (sub2 (lp gab.2.2) (lp gab.2.1)))/dot2 (sub2 (lp gab.2.2) (lp gab.2.1)) (sub2 (lp gab.2.2) (lp gab.2.1)))
            (J2 (lp gab.2.1)))))), gab.1::acc.2) := rfl

/-- Set entries are never overwritten by a step. -/
theorem stepWith_mono (uf : Q2 → Q2) (cs : Nat → Q2 → Q2) (lp : Nat → Q2)
    (acc : List (Option (Rat × Q2)) × List Nat) (gab : Nat × Nat × Nat) (g : Nat) (x : Rat × Q2)
    (h : acc.1.getD g none=some x) : (stepWith uf cs lp acc gab).1.getD g none=some x := by
  rw [stepWith_def']
  split
  · exact h
  · rename_i hs
    simp only []
    rw [getD_set_opt]
    split
    · rename_i hc
      obtain ⟨rfl,_⟩ := hc
      rw [h] at hs; simp at hs
    · exact h

section Inv
variable (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : LayoutState)
variable (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat)

/-- The inner fold of one pop of the face `f` (field `ff`) preserves the invariants. -/
theorem fold_inv (f : Nat) (ff : Rat × Q2) (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) :
    ∀ (l : List (Nat × Nat × Nat)), (∀ gab, gab∈l → gab∈adjOf sel f) →
    ∀ acc : List (Option (Rat × Q2)) × List Nat,
      acc.1.length=1797 → Parented P Hh N L sel root acc.1 → (∀ g, g∈acc.2 → (acc.1.getD g none).isSome) →
      acc.1.getD f none=some ff →
      let res := l.foldl (stepWith (fieldAt P Hh N L f ff) (capS P Hh N L) (lP P N L)) acc
      res.1.length=1797 ∧ Parented P Hh N L sel root res.1 ∧ (∀ g, g∈res.2 → (res.1.getD g none).isSome) ∧
        (∀ g x, acc.1.getD g none=some x → res.1.getD g none=some x)
  | [], _, acc, h1, h2, h3, _ => ⟨h1,h2,h3,fun _ _ h => h⟩
  | gab::l, hl, acc, h1, h2, h3, h4 => by
    simp only [List.foldl_cons]
    have hgab : gab∈adjOf sel f := hl gab (by simp)
    have hg1 : gab.1<1797 := by
      unfold adjOf at hgab
      obtain ⟨h,hh,hfm⟩ := List.mem_filterMap.mp hgab
      have := hsel h hh
      split at hfm
      · cases hfm; exact this.2
      · split at hfm
        · cases hfm; exact this.1
        · cases hfm
    let acc' := stepWith (fieldAt P Hh N L f ff) (capS P Hh N L) (lP P N L) acc gab
    have m1 : ∀ g x, acc.1.getD g none=some x → acc'.1.getD g none=some x :=
      fun g x h => stepWith_mono _ _ _ acc gab g x h
    have i1 : acc'.1.length=1797 := by
      show (stepWith _ _ _ acc gab).1.length=1797
      rw [stepWith_def']; split
      · exact h1
      · simp only [List.length_set]; exact h1
    have i2 : Parented P Hh N L sel root acc'.1 ∧ (∀ g, g∈acc'.2 → (acc'.1.getD g none).isSome) := by
      show Parented P Hh N L sel root (stepWith _ _ _ acc gab).1 ∧
        ∀ g, g∈(stepWith _ _ _ acc gab).2 → ((stepWith _ _ _ acc gab).1.getD g none).isSome
      rw [stepWith_def']
      split
      · exact ⟨h2,h3⟩
      · rename_i hs
        have hfg : f≠gab.1 := by intro e; rw [←e,h4] at hs; simp at hs
        constructor
        · intro g fg hg
          simp only [] at hg
          rw [getD_set_opt] at hg
          split at hg
          · rename_i hc
            obtain ⟨rfl,_⟩ := hc
            simp only [Option.some.injEq] at hg
            subst hg
            right
            refine ⟨f,ff,gab.2.1,gab.2.2,hgab,?_,?_⟩
            · simp only []
              rw [getD_set_opt,ite_neg' _ _ (fun h => hfg h.1.symm)]; exact h4
            · have hu := hinge_update (capG P Hh N L f) (capG P Hh N L gab.1) ff.1 ff.2
                (lP P N L gab.2.1) (lP P N L gab.2.2)
              exact ⟨hu.1,fun c1 c2 => (hu.2 c1 c2).1⟩
          · rcases h2 g fg hg with hr|⟨f',ff',a,b,ha,hf',hn⟩
            · exact Or.inl hr
            · right
              refine ⟨f',ff',a,b,ha,?_,hn⟩
              simp only []
              rw [getD_set_opt]
              split
              · rename_i hc; obtain ⟨e,_⟩ := hc; rw [e,hf'] at hs; simp at hs
              · exact hf'
        · intro g hg
          simp only [List.mem_cons] at hg
          simp only []
          rw [getD_set_opt]
          rcases hg with rfl|hg
          · rw [ite_pos' _ _ ⟨rfl,by rw [h1]; exact hg1⟩]; rfl
          · split
            · rfl
            · exact h3 g hg
    have := fold_inv f ff hsel l (fun g hg => hl g (by simp [hg])) acc' i1 i2.1 i2.2 (m1 f ff h4)
    exact ⟨this.1,this.2.1,this.2.2.1,fun g x h => this.2.2.2 g x (m1 g x h)⟩

theorem propStep_cons (st : List (Option (Rat × Q2)) × List Nat) (f : Nat) (rest : List Nat) (h : st.2=f::rest) :
    propStep P Hh N L sel st=(adjOf sel f).foldl
      (stepWith (fieldAt P Hh N L f ((st.1.getD f none).getD (0,(0,0)))) (capS P Hh N L) (lP P N L)) (st.1, rest) := by
  unfold propStep
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rename_i f' rest' heq
    rw [h] at heq
    injection heq with e1 e2
    subst e1; subst e2; rfl

theorem propStep_nil (st : List (Option (Rat × Q2)) × List Nat) (h : st.2=[]) : propStep P Hh N L sel st=st := by
  unfold propStep
  split
  · rfl
  · rename_i f' rest' heq; rw [h] at heq; cases heq

/-- The state invariant of `propagate`. -/
def PInv (st : List (Option (Rat × Q2)) × List Nat) : Prop :=
  st.1.length=1797 ∧ Parented P Hh N L sel root st.1 ∧ ∀ g, g∈st.2 → (st.1.getD g none).isSome

theorem propStep_inv (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (st : List (Option (Rat × Q2)) × List Nat)
    (h : PInv P Hh N L sel root st) : PInv P Hh N L sel root (propStep P Hh N L sel st) := by
  obtain ⟨h1,h2,h3⟩ := h
  cases hs : st.2 with
  | nil => rw [propStep_nil P Hh N L sel st hs]; exact ⟨h1,h2,h3⟩
  | cons f rest =>
    rw [propStep_cons P Hh N L sel st f rest hs]
    have hf : (st.1.getD f none).isSome := h3 f (by rw [hs]; simp)
    obtain ⟨ff,hff⟩ := Option.isSome_iff_exists.mp hf
    rw [hff]
    simp only [Option.getD_some]
    have := fold_inv P Hh N L sel root f ff hsel (adjOf sel f) (fun g hg => hg) (st.1, rest) h1 h2
      (fun g hg => h3 g (by rw [hs]; simp [hg])) hff
    exact ⟨this.1,this.2.1,this.2.2.1⟩

theorem iterN_inv {α : Type} (g : α → α) (I : α → Prop) (h : ∀ a, I a → I (g a)) :
    ∀ k a, I a → I (iterN g k a)
  | 0, _, ha => ha
  | k+1, a, ha => iterN_inv g I h k (g a) (h a ha)

/-- **M3c, invariant (i): every face set by `propagate` is the root or solves (N1) with a set
parent across an adjacent hinge of `sel`.** -/
theorem propagate_parented (hsel : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797) (hroot : root<1797) :
    Parented P Hh N L sel root (propagate P Hh N L sel root) := by
  have h0 : PInv P Hh N L sel root (((List.replicate 1797 none).set root (some (0, (0,0)))), [root]) := by
    refine ⟨by rw [List.length_set,List.length_replicate],?_,?_⟩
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
  exact (iterN_inv _ _ (propStep_inv P Hh N L sel root hsel) 1798 _ h0).2.1

end Inv

/-! ## Instances: X's hinges, X1's three components, compatibility from common corners -/

theorem selectedHinges_faces (N : Nat) (e : List Bool) (L : LayoutState) :
    ∀ h, h∈selectedHinges N e L → h.1<1797 ∧ h.2.1<1797 := by
  intro h hh
  unfold selectedHinges at hh
  simp only [] at hh
  have h1 := (List.mem_mergeSort).mp hh
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h1
  have hx' := List.mem_filter.mp hx
  have hlt := List.mem_range.mp hx'.1
  have hnp : isPortB (E0 x)=false := by
    have := hx'.2; simp only [Bool.and_eq_true,Bool.not_eq_true'] at this; exact this.2
  have hi := inc_spec x hlt
  have h2 : (I0 x).2<1797 := by
    rcases hi.2.2 with ⟨hp,_⟩|⟨_,_,h,_⟩
    · rw [hnp] at hp; cases hp
    · exact h
  split <;> exact ⟨hi.1,h2⟩

theorem port_root_lt (i : Nat) : (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0)<1797 := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ 3≤i by omega) with rfl|rfl|rfl|hi
  · have := port_faces_upper 0 (by omega); show (I0 (portIdx 0)).1<1797; omega
  · have := port_faces_upper 1 (by omega); show (I0 (portIdx 1)).1<1797; omega
  · have := port_faces_upper 2 (by omega); show (I0 (portIdx 2)).1<1797; omega
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by rw [List.length_map]; exact hi)]
    show 0<1797; omega

/-- **The three components of X1 are parented** (any points, heights, state). -/
theorem x1_layout_parented (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (e : List Bool) (i : Nat) :
    Parented P Hh N (layoutOf P N e) (selectedHinges N e (layoutOf P N e))
      (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0)
      (propagate P Hh N (layoutOf P N e) (selectedHinges N e (layoutOf P N e))
        (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0)) :=
  propagate_parented P Hh N _ _ _ (selectedHinges_faces N e _) (port_root_lt i)

/-- The compatibility premise of (N1) from common corners of nondegenerate layout faces. -/
theorem n1_of_common (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : LayoutState) (f g : Nat)
    (ff fg : Rat × Q2) (i j i' j' : Nat) (hi : i<3) (hj : j<3) (hi' : i'<3) (hj' : j'<3)
    (hf : det2 (sub2 (lP P N L (lface L f).2.1) (lP P N L (lface L f).1))
      (sub2 (lP P N L (lface L f).2.2) (lP P N L (lface L f).1))≠0)
    (hg : det2 (sub2 (lP P N L (lface L g).2.1) (lP P N L (lface L g).1))
      (sub2 (lP P N L (lface L g).2.2) (lP P N L (lface L g).1))≠0)
    (ha : corner (lface L f) i=corner (lface L g) i') (hb : corner (lface L f) j=corner (lface L g) j')
    (hn : N1 P Hh N L f ff g fg (lP P N L (corner (lface L f) i)) (lP P N L (corner (lface L f) j)))
    (hne : dot2 (sub2 (lP P N L (corner (lface L f) j)) (lP P N L (corner (lface L f) i)))
      (sub2 (lP P N L (corner (lface L f) j)) (lP P N L (corner (lface L f) i)))≠0) :
    fieldAt P Hh N L g fg (lP P N L (corner (lface L f) i))=fieldAt P Hh N L f ff (lP P N L (corner (lface L f) i)) ∧
    fieldAt P Hh N L g fg (lP P N L (corner (lface L f) j))=fieldAt P Hh N L f ff (lP P N L (corner (lface L f) j)) :=
  ⟨hn.1,hn.2 (by rw [capG_eq,capG_eq]; exact hinge_compatible _ _ _ _ hf hg i j i' j' hi hj hi' hj' ha hb) hne⟩

end ConvexUnfolding.SectionI.Ext
