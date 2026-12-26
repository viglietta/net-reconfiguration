module

public import ConvexUnfolding.Nets.Obstruction.FanGlue
public import ConvexUnfolding.Nets.Strong.SubtreeGlue

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A corner identification gives a simple checker-record fan

Every step of the retained corner equivalence follows a checker parent
through two faces carrying the same point. Loop erasure on the resulting
walk supplies the duplicate-free list in the inherited fan definition.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.FanGlue

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionG.ReachTools

private def carries (m : Mesh) (M : List Bool) (v : RationalArea.Q3) (i : Nat) : Prop :=
  i<CT.trF m M ∧ FwdB.SCorner v (DeterministicTreeChecker.face (CT.trIn m M) i)

private theorem carries_point (m : Mesh) (M : List Bool) (hr : RouteValid m M (traversal m M))
    (c : Nat × Nat) (hf : c.1<m.faces.length) :
    carries m M (LemmaP.pointOf m c) (sourceToOrder (traversal m M) c.1) := by
  let r := traversal m M
  let i := sourceToOrder r c.1
  obtain ⟨hi,hs⟩ := hr.2.2.2.2.2.2.2.1 c.1 hf
  have hi' : i<r.length := hi
  refine ⟨by simpa [CT.trF,CT.trIn] using hi,?_⟩
  have he : spatialCorner (DeterministicTreeChecker.face (records m r) i)
      ((visitAt r i).order.inverse.index (MeshGlue.fin3 c.2)) = LemmaP.pointOf m c := by
    rw [face_record m r i hi',spatialCorner_spatial,inverse_index,hs]
    rfl
  generalize hk : (visitAt r i).order.inverse.index (MeshGlue.fin3 c.2)=k at he
  rcases MaskPermutation.fin3_cases k with h|h|h
  · rw [h] at he
    exact Or.inl he.symm
  · rw [h] at he
    exact Or.inr (Or.inl he.symm)
  · rw [h] at he
    exact Or.inr (Or.inr he.symm)

theorem joined_of_edge (m : Mesh) (M : List Bool) (hr : RouteValid m M (traversal m M))
    (ei : Nat) (hei : ei<m.edges.length) (hb : M.getD ei false=true) :
    FwdB2.JoinedT m M (sourceToOrder (traversal m M) (edgeAt m ei).face0)
      (sourceToOrder (traversal m M) (edgeAt m ei).face1) := by
  let r := traversal m M
  obtain ⟨i,h0,hi,hed⟩ := SubtreeGlue.edge_visit m M r hr ei hei hb
  have hp := (hr.2.2.2.2.2.2.2.2.1 i h0 hi).1
  have hpi : (visitAt r i).parent<r.length := Nat.lt_trans hp hi
  have hsi := (hr.2.2.2.2.2.2.1 i hi).2
  have hsp := (hr.2.2.2.2.2.2.1 _ hpi).2
  have step : FwdB2.JoinedT m M (visitAt r i).parent i :=
    Or.inl ⟨h0,parent_record m r i hi⟩
  rcases hed with ⟨ha,hb'⟩|⟨hb',ha⟩
  · rw [ha,hb',hsi,hsp]
    exact step
  · rw [ha,hb',hsi,hsp]
    exact Or.comm.mp step

private def stepAt (m : Mesh) (M : List Bool) (v : RationalArea.Q3) (i j : Nat) : Prop :=
  FwdB2.JoinedT m M i j ∧ carries m M v i ∧ carries m M v j

private theorem stepAt_symm {m : Mesh} {M : List Bool} {v : RationalArea.Q3}
    (i j : Nat) (h : stepAt m M v i j) : stepAt m M v j i :=
  ⟨Or.comm.mp h.1,h.2.2,h.2.1⟩

private theorem marked_walk (m : Mesh) (M : List Bool) (hm : MeshValid m)
    (hr : RouteValid m M (traversal m M)) {c d : Nat × Nat} (hid : MeshGlue.MeshIdentified m M c d) :
    Reach (stepAt m M (LemmaP.pointOf m c)) (sourceToOrder (traversal m M) c.1)
      (sourceToOrder (traversal m M) d.1) := by
  induction hid with
  | refl => exact .refl
  | left ei hei hb =>
    have eqp := LemmaP.meshIdentified_point m M hm _ _ (.left ei hei hb)
    exact reach_single ⟨joined_of_edge m M hr ei hei hb,
      carries_point m M hr _ (hm.2.2 ei hei).1,eqp ▸ carries_point m M hr _ (hm.2.2 ei hei).2.1⟩
  | right ei hei hb =>
    have eqp := LemmaP.meshIdentified_point m M hm _ _ (.right ei hei hb)
    exact reach_single ⟨joined_of_edge m M hr ei hei hb,
      carries_point m M hr _ (hm.2.2 ei hei).1,eqp ▸ carries_point m M hr _ (hm.2.2 ei hei).2.1⟩
  | symm h ih =>
    rw [← LemmaP.meshIdentified_point m M hm _ _ h]
    exact reach_symm stepAt_symm ih
  | trans h _ ih ij =>
    rw [← LemmaP.meshIdentified_point m M hm _ _ h] at ij
    exact reach_trans ih ij

private theorem fan_suffix (m : Mesh) (M : List Bool) (P : Nat → Prop) (j b : Nat)
    (l : List Nat) (hb : b∈l) (hl : l.getLast?=some j) (hnd : l.Nodup)
    (hch : FwdB2.FanChainT m M l) (hP : ∀ t∈l, P t) :
    ∃ t : List Nat, (b::t).getLast?=some j ∧ (b::t).Nodup ∧ FwdB2.FanChainT m M (b::t) ∧
      ∀ n∈b::t, P n := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    rcases List.mem_cons.mp hb with h|h
    · subst b
      exact ⟨t,hl,hnd,hch,hP⟩
    · cases t with
      | nil => simp at h
      | cons u us =>
        exact ih h (by simpa using hl) hnd.tail hch.2
          (fun n hn => hP n (List.mem_cons_of_mem _ hn))

private theorem simple_fan (m : Mesh) (M : List Bool) (v : RationalArea.Q3) (j i : Nat)
    (hj : carries m M v j) (hw : Reach (stepAt m M v) j i) :
    ∃ t : List Nat, (i::t).getLast?=some j ∧ (i::t).Nodup ∧ FwdB2.FanChainT m M (i::t) ∧
      ∀ n∈i::t, carries m M v n := by
  induction hw with
  | refl => exact ⟨[],rfl,by simp,trivial,by simpa using hj⟩
  | @step a b _ hab ih =>
    obtain ⟨t,hl,hnd,hch,hP⟩ := ih
    by_cases hmem : b∈a::t
    · exact fan_suffix m M _ j b _ hmem hl hnd hch hP
    · refine ⟨a::t,by simpa using hl,List.nodup_cons.mpr ⟨hmem,hnd⟩,⟨Or.comm.mp hab.1,hch⟩,?_⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl|hn
      · exact hab.2.2
      · exact hP n hn

/-- A walk along checker hinges whose endpoints carry the same named
spatial vertex gives the inherited duplicate-free fan. -/
theorem fan_from_walk (m : Mesh) (M : List Bool) (v : RationalArea.Q3) (i j : Nat)
    (hi : i<CT.trF m M ∧ FwdB.SCorner v (DeterministicTreeChecker.face (CT.trIn m M) i))
    (hw : Reach (fun a b => FwdB2.JoinedT m M a b ∧
      (a<CT.trF m M ∧ FwdB.SCorner v (DeterministicTreeChecker.face (CT.trIn m M) a)) ∧
      (b<CT.trF m M ∧ FwdB.SCorner v (DeterministicTreeChecker.face (CT.trIn m M) b))) i j) :
    FwdB2.FanT m M i j := by
  change Reach (stepAt m M v) i j at hw
  have hj : carries m M v j := by
    induction hw with
    | refl => exact hi
    | step _ h _ => exact h.2.2
  obtain ⟨t,hl,hn,hc,hall⟩ := simple_fan m M v j i hj (reach_symm stepAt_symm hw)
  exact ⟨i::t,v,rfl,hl,hn,hc,hall⟩

/-- A marked mesh corner gives a duplicate-free fan in checker record order. -/
theorem fan_of_marked_corner (m : Mesh) (M : List Bool) (hm : MeshValid m)
    (hr : RouteValid m M (traversal m M)) (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length)
    (k : Fin 3) (hmark : MeshGlue.meshGlueB m M f g k.val=true) :
    FwdB2.FanT m M (sourceToOrder (traversal m M) f) (sourceToOrder (traversal m M) g) := by
  obtain ⟨l,_,hid⟩ := (GluedPart.meshGlueB_iff m M hm f g k.val hf hg k.isLt).mp hmark
  have hw := marked_walk m M hm hr hid.symm
  obtain ⟨t,hLast,hnd,hchain,hall⟩ := simple_fan m M _ _ _ (carries_point m M hr (g,l) hg) hw
  exact ⟨_::t,_,rfl,hLast,hnd,hchain,hall⟩

/-- A pair of real checker records either has no glued corner or already fits
the U(b) fan branch. This classification has no placement premise. -/
theorem unglued_or_fan (m : Mesh) (M : List Bool) (hm : MeshValid m)
    (hr : RouteValid m M (traversal m M)) (i j : Nat) (hi : i<CT.trF m M) (hj : j<CT.trF m M) :
    PairClasses.Unglued m M (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) ∨ FwdB2.FanT m M i j := by
  let r := traversal m M
  let f := FwdB2.mfOf m M i
  let g := FwdB2.mfOf m M j
  have hfi := hr.2.2.2.2.2.2.1 i (by simpa [CT.trF,CT.trIn] using hi)
  have hgi := hr.2.2.2.2.2.2.1 j (by simpa [CT.trF,CT.trIn] using hj)
  by_cases hmark : ∃ k : Fin 3, MeshGlue.meshGlueB m M f g k.val=true
  · obtain ⟨k,hk⟩ := hmark
    have fan := fan_of_marked_corner m M hm hr f g hfi.1 hgi.1 k hk
    have hs : sourceToOrder r f=i := hfi.2
    have ht : sourceToOrder r g=j := hgi.2
    change FwdB2.FanT m M (sourceToOrder r f) (sourceToOrder r g) at fan
    exact Or.inr (by simpa only [hs,ht] using fan)
  · left
    refine ⟨?_,?_⟩
    · rintro ⟨ei,hei,hb,⟨ha,hb'⟩|⟨ha,hb'⟩⟩
      · let e := edgeAt m ei
        apply hmark
        refine ⟨e.left0,(GluedPart.meshGlueB_iff m M hm f g _ hfi.1 hgi.1 e.left0.isLt).mpr ?_⟩
        exact ⟨e.left1.val,e.left1.isLt,by dsimp only [f,g]; rw [←ha,←hb']; exact .left ei hei hb⟩
      · let e := edgeAt m ei
        apply hmark
        refine ⟨e.left1,(GluedPart.meshGlueB_iff m M hm f g _ hfi.1 hgi.1 e.left1.isLt).mpr ?_⟩
        exact ⟨e.left0.val,e.left0.isLt,by dsimp only [f,g]; rw [←ha,←hb']; exact .symm (.left ei hei hb)⟩
    · intro k
      cases hk : MeshGlue.meshGlueB m M f g k.val with
      | false => rfl
      | true => exact False.elim (hmark ⟨k,hk⟩)

end ConvexUnfolding.SectionJ.FanGlue

#print axioms ConvexUnfolding.SectionJ.FanGlue.fan_of_marked_corner

#print axioms ConvexUnfolding.SectionJ.FanGlue.unglued_or_fan

#print axioms ConvexUnfolding.SectionJ.FanGlue.fan_from_walk
