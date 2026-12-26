module

public import ConvexUnfolding.Nets.Obstruction.FacePositions

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every simple retained face path at an actual vertex is a link interval
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.LinkInterval

open ConvexUnfolding.BinaryTarget ConvexUnfolding.MaskAdapter ConvexUnfolding.SectionI.Strong
open ConvexUnfolding.SectionI.Val (sort3 nxt nxt_lt LinkCycle)
open FacePositions (At Occurs label)

private theorem size (n k : Nat) (f : Nat → Nat) (bound : ∀i, i<k → f i<n)
    (simple : ∀i j, i<j → j<k → f i≠f j) : k≤n := by
  let l := List.ofFn (n:=k) (fun j => f j.val)
  have len : l.length=k := by simp [l]
  have nodup : l.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa only [l,List.getElem_ofFn] using simple i j hij (by omega)
  have sub : l⊆List.range n := by
    intro x hx
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hx
    rw [←e,List.mem_range]
    simpa only [l,List.getElem_ofFn] using bound i (by omega)
  have t := nodup.length_le_of_subset sub
  simpa only [len,List.length_range] using t

/-- The face labels of an arbitrary retained, nonrepeating path with a common
physical anchor are encountered in the supplied order on an actual reindexing
of the target's vertex link. -/
theorem ordered (data : Data) (m : Mesh) (hm : meshFromData data=some m) (a : Nat) (cyc : List Nat)
    (hc : LinkCycle (faceLabels data) a cyc) (mask : List Bool) (F : Nat → Nat) (k : Nat) (hk : 0<k)
    (hf : ∀i, i<k → F i<m.faces.length) (hs : ∀i j, i<j → j<k → F i≠F j)
    (anchor : ∀i, i<k → ∃u, BodyFacets.labAt (label data (F i)) u=a)
    (hinge : ∀i, i+1<k → PairClasses.Hinge m mask (F i) (F (i+1))) :
    ∃l, LinkCycle (faceLabels data) a l ∧ k≤l.length ∧ ∀i, i<k → At data a l (F i) i := by
  classical
  have loc (i : Nat) (hi : i<k) : ∃u, At data a cyc (F i) u := by
    obtain ⟨j,ej⟩ := anchor i hi
    apply FacePositions.exists_position data m hm a cyc hc (F i) (hf i hi)
    rw [←ej]; exact BodyFacets.labAt_cases _ _
  let f := fun i => if hi : i<k then Classical.choose (loc i hi) else 0
  have at' (i : Nat) (hi : i<k) : At data a cyc (F i) (f i) := by
    simpa only [f,dite_eq_left hi] using Classical.choose_spec (loc i hi)
  have bound (i : Nat) (hi : i<k) := (at' i hi).1
  have simple (i j : Nat) (hij : i<j) (hj : j<k) : f i≠f j := by
    intro eq
    have h := at' j hj
    rw [←eq] at h
    exact hs i j hij hj (FacePositions.position_injective data m hm a cyc _ _ _ (hf i (by omega)) (hf j hj) (at' i (by omega)) h)
  have kl := size cyc.length k f bound simple
  have adj (i : Nat) (hi : i+1<k) : f (i+1)=nxt cyc.length (f i) ∨ f (i+1)=CycleWalk.pred cyc.length (f i) := by
    obtain ⟨u,eu⟩ := anchor i (by omega)
    obtain ⟨v,ev⟩ := anchor (i+1) hi
    obtain ⟨b,hba,hb1,hb2⟩ := FacePositions.common_label data m hm mask _ _ (hf i (by omega)) (hf (i+1) hi)
      (hinge i hi) a u v eu ev
    exact FacePositions.positions_adjacent data a cyc hc _ _ _ _ b (at' i (by omega)) (at' _ hi)
      (simple _ _ (by omega) hi) hba hb1 hb2
  have hk' := hc.1
  have p0 := bound 0 hk
  rcases CycleWalk.step_dir cyc.length k f bound simple adj with dir|dir
  · let l := CycleWalk.reorder true cyc (f 0)
    have len : l.length=cyc.length := by simp [l,CycleWalk.reorder]
    have ep (i : Nat) (hi : i<k) : CycleWalk.pos true cyc.length (f 0) i=f i := by
      induction i with
      | zero => exact CycleWalk.pos_zero _ _ _ p0
      | succ i ih =>
        have e : nxt cyc.length i=i+1 := by unfold nxt; split <;> omega
        rw [←e,CycleWalk.pos_step _ _ _ _ p0 (by omega),ite_eq_left (by decide),ih (by omega)]
        rw [e]; exact (dir i hi).symm
    refine ⟨l,CycleWalk.reorder_link _ _ _ hc true _ p0,by omega,fun i hi => ⟨by omega,?_⟩⟩
    rw [len,CycleWalk.idx _ _ _ _ (by omega),CycleWalk.idx _ _ _ _ (nxt_lt _ _ (by omega)),
      CycleWalk.pos_step _ _ _ _ p0 (by omega),ite_eq_left (by decide),ep i hi]
    exact (at' i hi).2
  · let s := nxt cyc.length (f 0)
    have ps : s<cyc.length := nxt_lt _ _ (by omega)
    let l := CycleWalk.reorder false cyc s
    have len : l.length=cyc.length := by simp [l,CycleWalk.reorder]
    have ep (i : Nat) (hi : i<k) : CycleWalk.pos false cyc.length s i=nxt cyc.length (f i) := by
      induction i with
      | zero => exact CycleWalk.pos_zero _ _ _ ps
      | succ i ih =>
        have e : nxt cyc.length i=i+1 := by unfold nxt; split <;> omega
        rw [←e,CycleWalk.pos_step _ _ _ _ ps (by omega),ite_eq_right (by decide),ih (by omega),
          CycleWalk.inv_forward _ _ (bound i (by omega)),e,dir i hi,CycleWalk.inv_backward _ _ (bound i (by omega))]
    refine ⟨l,CycleWalk.reorder_link _ _ _ hc false _ ps,by omega,fun i hi => ⟨by omega,?_⟩⟩
    rw [len,CycleWalk.idx _ _ _ _ (by omega),CycleWalk.idx _ _ _ _ (nxt_lt _ _ (by omega)),
      CycleWalk.pos_step _ _ _ _ ps (by omega),ite_eq_right (by decide),ep i hi,
      CycleWalk.inv_forward _ _ (bound i hi),CycleWalk.sorted_swap]
    exact (at' i hi).2

end ConvexUnfolding.SectionJ.LinkInterval

#print axioms ConvexUnfolding.SectionJ.LinkInterval.ordered
