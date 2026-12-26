import Bridge.PatchTests
import Bridge.ForwardContacts

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter SectionI.Strong SingleCut Chain
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q L H C A k f : Nat} {mask : List Bool}
    (s : Scene I reg p q H C A k f mask)

theorem internal (h : Routing.At (reg.full.kept mask) (Sequence.flags I.problem))
    (pr : p ≤ f) (fine : Precision I.problem p q L) {i j : Nat}
    (hi : i ∈ reg.join.patch.faces) (hj : j ∈ reg.join.patch.faces)
    (unglued : PairClasses.Unglued M mask i j) (u v : Fin 3)
    (eq : GuardOrder.label D i u = GuardOrder.label D j v)
    (large : 3 ≤ GuardOrder.label D i u) :
    Drawing.Apart (s.actual i) (s.actual j) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  have cy := corner_label reg hy v
  change GuardOrder.label D (index D x) u = GuardOrder.label D (index D y) v at eq
  rw [← eq] at cy
  obtain ⟨_,_,_,_,_,m,o,t⟩ := classify reg h fine hx hy unglued large (corner_label reg hx u) cy
  obtain ⟨_,z⟩ := rays fine m
  rcases t with t|t
  · exact cross s pr fine m o z t
  · exact Drawing.Apart.symm (cross s pr fine m o z t)

end
end Bridge.Forward.Fan

namespace Bridge.Emit.Fixed.Tuning
open ConvexUnfolding MaskAdapter SingleCut Forward
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
variable (s : Tuning) (I : Input)

theorem patch_scale : s.p I ≤ s.f I := by
  have big := s.apexA I
  have bound := s.windows I
  unfold width GuardBudget.bits GuardErrors.precision at bound
  omega

theorem internal_contacts : s.ContactAt I (3 ≤ ·) := by
  intro M b a j _ z i hi l hl _ split u v eq large
  exact Fan.internal z (Fan.routed I.2 b a j) (s.patch_scale I) (s.fine I)
    hi hl split u v eq large

end
end Bridge.Emit.Fixed.Tuning
