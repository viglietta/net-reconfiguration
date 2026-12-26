import Bridge.WithinFace
import Bridge.MixedDistance
import Bridge.PatchMarked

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

structure Live (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (mask : List Bool) : Prop where
  canonical : Canonical reg mask
  link : reg.full.kept mask 2 3

theorem live (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)) :
    Live reg (hinges I reg a j) := by
  refine ⟨canonical reg a j,?_⟩
  have h : Routing.At (reg.full.kept (hinges I reg a j)) (Sequence.flags I.problem) :=
    Routing.routed (frameOf reg) (ExteriorRoute.outside reg.join) I rfl a j
  exact Routing.link (a:=2) (x:=3) h

variable {reg}

theorem cap_hinge (l : Live reg mask) :
    Adjacent M mask (face reg 0) (face reg 1) :=
  mesh_hinge reg (f:=cap 0) (g:=cap 1)
    ⟨cap_mem _ _,cap_mem _ _,by decide,2,3,by decide,
      .inl rfl,.inr (.inr rfl),.inr (.inl rfl),.inr (.inr rfl),l.link⟩

private theorem port_or_other (x : Nat) (hx : x < 2697) :
    x = portIdx 0 ∨ x = portIdx 1 ∨ x = portIdx 2 ∨ isPortB (E0 x) = false := by
  by_cases h : x = portIdx 0
  · exact .inl h
  by_cases i : x = portIdx 1
  · exact .inr (.inl i)
  by_cases j : x = portIdx 2
  · exact .inr (.inr (.inl j))
  refine .inr (.inr (.inr (nonport_of_ne 1 _ hx ?_)))
  intro c hc
  rw [port_eq 1 _ hc]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl|rfl|rfl <;> assumption

theorem adjacent (l : Live reg mask) {u v : Nat} (hu : u ≠ 2)
    (pair : (u,v) ∈ Ext.localPairs CanB.e0) :
    Adjacent M mask (face reg u) (face reg v) := by
  simp only [Ext.localPairs,List.mem_append,List.mem_singleton,Prod.mk.injEq,
    List.mem_map,List.mem_filter,List.mem_range] at pair
  rcases pair with ⟨x,⟨hx,bit⟩,eq⟩|⟨rfl,rfl⟩
  · rcases port_or_other x hx with rfl|rfl|rfl|np
    · change (2,bridgeFace 0 + 3) = (u,v) at eq
      exact (hu (congrArg Prod.fst eq.symm)).elim
    · change (1,bridgeFace 1 + 3) = (u,v) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [exterior]
      exact Mixed.anchor_adj l.canonical (a:=1) (.inr (.inl rfl))
    · change (0,bridgeFace 2 + 3) = (u,v) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [exterior]
      exact Mixed.anchor_adj l.canonical (a:=0) (.inl rfl)
    · rw [Ext.localEnds,np] at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [exterior,exterior]
      exact edge_adj reg hx ((l.canonical x hx).trans bit)
        (ExteriorRoute.link reg.join x hx np)
  · exact cap_hinge l

theorem flip {u v : Nat} (a : Adjacent M mask u v) : Adjacent M mask v u := by
  obtain ⟨e,he,b,h|h⟩ := a
  · exact ⟨e,he,b,.inr h.symm⟩
  · exact ⟨e,he,b,.inl h.symm⟩

variable (w : Table) {s : Step}
theorem join (l : Live reg mask) (hs : s ∈ w.steps) (hn : sG s ≠ sF s) :
    Adjacent M mask (face reg (w.loc (sG s))) (face reg (w.loc (sF s))) := by
  obtain ⟨hg,hf⟩ := w.bounded s hs
  have g := (w.record _ hg).1
  have f := (w.record _ hf).1
  rcases w.kept s hs hn with h|h
  · exact adjacent l (by omega) h
  · exact flip (adjacent l (by omega) h)

theorem step_label (hs : s ∈ w.steps) (hn : sG s ≠ sF s) {a b : Fin 3}
    (key : (a.val = sKa s ∧ b.val = sFa s) ∨ (a.val = sKb s ∧ b.val = sFb s)) :
    mark w.fc (sG s) a = mark w.fc (sF s) b := by
  have h := List.all_eq_true.mp w.labels s hs
  have p := List.all_eq_true.mp h _ (List.mem_range.mpr a.isLt)
  have q := of_decide_eq_true (List.all_eq_true.mp p _ (List.mem_range.mpr b.isLt))
  exact (q.2.resolve_left hn).mpr key

theorem step_read (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (hs : s ∈ w.steps) (hn : sG s ≠ sF s) {a b : Fin 3}
    (key : (a.val = sKa s ∧ b.val = sFa s) ∨ (a.val = sKb s ∧ b.val = sFb s)) :
    GuardOrder.label D (face reg (w.loc (sG s))) ((rot reg w (sG s)).index a) =
      GuardOrder.label D (face reg (w.loc (sF s))) ((rot reg w (sF s)).index b) := by
  obtain ⟨hg,hf⟩ := w.bounded s hs
  rw [read reg w hg,read reg w hf,step_label w hs hn key]

end
end Bridge.Forward.Within
