import Bridge.WithinAdjacency

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

open SectionI.PropW.IdentCore SectionI.Interface
open SingleCut SectionJ.TheoremT.SourcePhase
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

open Chain
open Chain.Cuts hiding Table
open RationalTreeDevelopment SectionI.Fib
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    {p q H C A k f : Nat} {mask : List Bool}

open ConnectedDevelopment CanonicalTreeUnfolding
open SectionH.CountingExterior.ExteriorDecode

open SectionJ.Development SectionI.TheoremT
variable {reg} (w : Table) (z : Scene I reg p q H C A k f mask)
    {L : Nat} (fine : Precision I.problem p q L) (l : Live reg mask)

include l fine in
theorem anchor : pull reg w z.reference w.root = wPhysicalTriangle w.fc w.root := by
  have fixedAt : Placed D M mask (GuardReady.chart I p q H) z.Lay (face reg (w.loc w.root)) := by
    rcases w.rootLoc with e|e
    · rw [e]
      exact placed_column reg z.route z.frame _
        (List.mem_map_of_mem ((ColumnFaces.face_iff _ _).mpr (cap_mem _ 0)))
    · rw [e,exterior]
      have kept := (l.canonical (portIdx 0) (E0_port 0 (by decide)).2).trans
        (decoded_port_bit 1 (by decide) CanB.e0 CanB.decode_e0 0 (by decide))
      exact upper_seed reg z.route fine z.frame (by decide : 0 < 3) kept
  have all (a : Fin 3) : corner (pull reg w z.reference w.root) a =
      corner (wPhysicalTriangle w.fc w.root) a := by
    rw [pull,corner_permute,w_phys_corner,w.rootFlat,Scene.reference,fixedAt,
      read reg w w.rootLt,xy _ _ _ _ _ ((w.record w.root w.rootLt).2.2.1 a)]
  exact triangle_eq_of_hinge_corners _ _ 0 1 (by decide) (all 0) (all 1) (all 2)

include l in
theorem agree {s : Step} (hs : s ∈ w.steps) (hn : sG s ≠ sF s) {a b : Fin 3}
    (key : (a.val = sKa s ∧ b.val = sFa s) ∨ (a.val = sKb s ∧ b.val = sFb s)) :
    corner (pull reg w z.reference (sG s)) a = corner (pull reg w z.reference (sF s)) b ∧
    velocity reg w z.speed (sG s) a = velocity reg w z.speed (sF s) b := by
  rw [pull,pull,corner_permute,corner_permute]
  exact GuardHinge.agree reg.mesh (Fan.valid reg) z.glued.1 z.glued.2.2
    (join w l hs hn) (step_read w reg hs hn key)

theorem at_root {s : Step} (hs : s ∈ w.steps) (h : sG s = sF s) :
    sG s = w.root ∧ sKa s = 0 ∧ sKb s = 1 := by
  have facts := w.hinges s hs
  simp only [wListedHinge,h,ite_true,decide_eq_true_eq] at facts
  exact ⟨h.trans facts.1,facts.2⟩

theorem slots {s : Step} (hs : s ∈ w.steps) (hn : sG s ≠ sF s) :
    sKa s < 3 ∧ sKb s < 3 ∧ sFa s < 3 ∧ sFb s < 3 := by
  have facts := w.hinges s hs
  simp only [wListedHinge,hn,ite_false,decide_eq_true_eq] at facts
  obtain ⟨_,_,ha,hb,_,hc,hd,_⟩ := facts
  exact ⟨ha,hb,hc,hd⟩

include l fine in
theorem placement (i : Nat) (hi : i < w.n) :
    pull reg w z.reference i = wPhysicalTriangle w.fc i := by
  have path := w_parent_reach w.steps w.root w.ready
    (fun _ hs h => (at_root w hs h).1) i (w.covered i hi)
  apply hinge_graph_unique _ _ _ _ (anchor w z fine l) _ _ i path
  · rintro _ _ ⟨s,hs,rfl,rfl,_⟩
    exact metric w z _ (w.bounded s hs).1
  rintro _ _ ⟨s,hs,rfl,rfl,hn⟩
  obtain ⟨ha,hb,hc,hd⟩ := slots w hs hn
  let a : Fin 3 := ⟨sKa s,ha⟩
  let b : Fin 3 := ⟨sKb s,hb⟩
  let c : Fin 3 := ⟨sFa s,hc⟩
  let d : Fin 3 := ⟨sFb s,hd⟩
  obtain ⟨ab,cd,x,y,opp⟩ := w_flat_retained_hinge w.fc w.listed w.nh w.root w.idx s
    (w.hinges s hs) hn a b c d rfl rfl rfl rfl
  have ca := (agree w z l hs hn (a:=a) (b:=c) (.inl ⟨rfl,rfl⟩)).1
  have db := (agree w z l hs hn (a:=b) (b:=d) (.inr ⟨rfl,rfl⟩)).1
  refine ⟨c,d,a,b,ab,ca.symm,db.symm,?_,?_,?_,?_⟩
  · simpa only [w_phys_corner] using x.symm
  · simpa only [w_phys_corner] using y.symm
  · simp only [pull,corner_permute,index_remaining _ _ _ ab,index_remaining _ _ _ cd]
    exact GuardHinge.opposite reg.mesh (Fan.valid reg) z.glued.1 z.glued.2.2 z.glued.2.1
      (flip (join w l hs hn)) (order_ne _ cd) (order_ne _ ab)
      (step_read w reg hs hn (a:=a) (b:=c) (.inl ⟨rfl,rfl⟩)).symm
      (step_read w reg hs hn (a:=b) (b:=d) (.inr ⟨rfl,rfl⟩)).symm
  · simpa only [w_phys_corner] using opposite_symm _ _ _ _ opp

end
end Bridge.Forward.Within
