import Bridge.ExteriorBits
import ConvexUnfolding.Nets.Canonical.DecodeE0

namespace Bridge.ExteriorRoute
open ConvexUnfolding MaskAdapter ExteriorFrame Regions
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionG.LabelGluing
open ExteriorMesh
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

variable {M : Mesh} {flags : List Bool} (p : Join M flags)

def Ports : Prop :=
  ∀ c, c < 3 → ∃ x ∈ p.patch.faces,
    Hinge.Pair (first M (p.edge (portIdx c))) (second M (p.edge (portIdx c)))
      x (p.face (I0 (portIdx c)).1)

structure Attach : Prop where
  ports : Ports p
  cover : ∀ y, y < M.faces.length →
    y ∈ p.patch.faces ∨ ∃ i, i < 1797 ∧ y = p.face i

theorem link (i : Nat) (hi : i < 2697) (np : isPortB (E0 i) = false) :
    Hinge.Pair (first M (p.edge i)) (second M (p.edge i))
      (p.face (I0 i).1) (p.face (I0 i).2) := by
  rw [← lkI]
  rw [← lkE] at np
  exact p.check i hi np

variable (w : List Bool)

private theorem symm {x y : Nat} (h : RowRoute.adj (frame p) (cuts p w) x y) :
    RowRoute.adj (frame p) (cuts p w) y x := by
  rcases h with ⟨a,b⟩|⟨k,mem,j⟩
  · exact .inl ⟨b,a⟩
  · exact .inr ⟨k,mem,j.symm⟩

private theorem inner {x y : Nat}
    (h : InnerAdj 2697 (extEnds 1) (port 1) w x y) :
    RowRoute.adj (frame p) (cuts p w) (p.face (x - 3)) (p.face (y - 3)) := by
  obtain ⟨k,hk,bit,other,pair⟩ := h
  have np := nonport_of_ne 1 k hk other
  refine .inr ⟨p.edge k,present p w k hk bit,?_⟩
  rw [extEnds_nonport 1 k hk np] at pair
  change ((I0 k).1 + 3 = x ∧ (I0 k).2 + 3 = y) ∨
    ((I0 k).1 + 3 = y ∧ (I0 k).2 + 3 = x) at pair
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [Nat.add_sub_cancel,Nat.add_sub_cancel]
  · exact link p k hk np
  · exact Or.symm (link p k hk np)

private theorem path {x y : Nat}
    (h : ConnectedDevelopment.Reach (InnerAdj 2697 (extEnds 1) (port 1) w) x y) :
    SingleCut.Reach (RowRoute.adj (frame p) (cuts p w)) (p.face (x - 3)) (p.face (y - 3)) := by
  induction h with
  | refl => exact .refl _
  | step _ e ih => exact ih.trans (.single (inner p w e))

theorem joined (ports : Ports p) (ok : ExteriorDecode.decode 1 w = true)
    (i : Nat) (hi : i < 1797) :
    ∃ x ∈ p.patch.faces,
      SingleCut.Reach (RowRoute.adj (frame p) (cuts p w)) x (p.face i) := by
  obtain ⟨_,kept,_,comp,_,_,reach⟩ := ExteriorDecode.decode_sound 1 (by decide) w ok
  obtain ⟨hc,hr⟩ := reach (i+3) (by omega) (by omega)
  let c := comp (i+3)
  have valid : c < 3 := hc
  obtain ⟨x,hx,pair⟩ := ports c valid
  have bit := kept c valid
  rw [port_eq 1 c valid] at bit
  have step : RowRoute.adj (frame p) (cuts p w) x (p.face (I0 (portIdx c)).1) :=
    .inr ⟨p.edge (portIdx c),present p w _ (E0_port c valid).2 bit,pair⟩
  have tail := path p w hr
  rw [ExteriorDecode.portOuter_eq 1 (by decide) _ hc,Nat.add_sub_cancel,
    Nat.add_sub_cancel] at tail
  exact ⟨x,hx,.step step tail⟩

theorem of_decode (a : Attach p) (ok : ExteriorDecode.decode 1 w = true) :
    RowRoute.Exterior (frame p) (cuts p w) := by
  have decoded := ExteriorDecode.decode_sound 1 (by decide) w ok
  refine ⟨(count p w decoded.1).trans decoded.2.2.1,?_⟩
  have all (y : Nat) (hy : y < M.faces.length) :
      ∃ x ∈ p.patch.faces, SingleCut.Reach (RowRoute.adj (frame p) (cuts p w)) x y := by
    rcases a.cover y hy with inside|⟨i,hi,rfl⟩
    · exact ⟨y,inside,.refl _⟩
    · exact joined p w a.ports ok i hi
  intro y hy
  obtain ⟨x,hx,beginning⟩ := all 0 (by omega)
  obtain ⟨z,hz,ending⟩ := all y hy
  exact (beginning.reverse (symm p w)).trans (.step (.inl ⟨hx,hz⟩) ending)

def outside := cuts p SectionI.CanB.e0

theorem exterior (a : Attach p) : RowRoute.Exterior (frame p) (outside p) :=
  of_decode p _ a SectionI.CanB.decode_e0

theorem route (a : Attach p) (mesh : MeshValid M) {n : Nat} (I : SingleCut.Instance n)
    (shape : flags = Sequence.flags I.problem)
    (seats : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (switches : SingleCut.Column.Switches (SingleCut.Slots.Item I.problem.cnf)) :
    let h := RowConnectivity.word (frame p) (outside p) I shape seats switches
    RouteValid M h (traversal M h) :=
  (RowRoute.iff_exterior (frame p) (outside p) I shape seats switches mesh).mpr (exterior p a)

end Bridge.ExteriorRoute
