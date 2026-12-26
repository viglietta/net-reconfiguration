import Bridge.RootAxis
import Bridge.CertifiedReverse

namespace Bridge.Forward.Fan.Root
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.PropW SectionI.Strong SectionI.TheoremT
open SectionC.DyadicBounds SectionC.CircuitBounds RationalArea
open SingleCut Chain Chain.Cuts ColumnFaces
open Chain.Patch (dart)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 650000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f L : Nat} {mask : List Bool}
    (s : Scene I reg p q H C A k f mask)

theorem contacts (h : Routing.At (reg.full.kept mask) (Sequence.flags I.problem))
    (fine : Precision I.problem p q L) (bit : C = Concrete.bits I p q H)
    (big : 12*(C+2) ≤ fractionBits (Padded.count I.problem) f + 150) (pr : p ≤ f)
    {i j : Nat} (hi : i ∈ reg.join.patch.faces) (hj : j ∈ reg.join.patch.faces)
    (ne : i ≠ j) (split : PairClasses.Unglued M mask i j) (u v : Fin 3)
    (eq : GuardOrder.label D i u = GuardOrder.label D j v) (hc : GuardOrder.label D i u < 3) :
    Drawing.Apart (s.actual i) (s.actual j) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
  have cx := corner_label reg hx u
  have cy := corner_label reg hy v
  change GuardOrder.label D (Fan.index D x) u = GuardOrder.label D (Fan.index D y) v at eq
  rw [← eq] at cy
  by_cases sole : NoInterior x y
  · have diff : x ≠ y := fun e => ne (congrArg (Fan.index D) e)
    rcases ordered hc hx cx hy cy diff with path|path
    · exact path.apart s h fine bit big hx hy hc cx cy sole
        (fun glue => Same.impossible reg hx hy split glue)
    · exact Drawing.Apart.symm (path.apart s h fine bit big hy hx hc cy cx
        (fun i m n => sole i n m) (fun glue => Same.impossible reg hx hy split glue.symm))
  · unfold NoInterior at sole
    obtain ⟨a,k⟩ := Classical.not_forall.mp sole
    obtain ⟨mx,n⟩ := Classical.not_forall.mp k
    obtain ⟨my,o⟩ := Classical.not_forall.mp n
    have r := read reg hx mx
    exact internal s h pr fine hi hj split _ _ (r.trans (read reg hy my).symm)
      (by rw [r]; exact Nat.le_of_not_gt o)

end
end Bridge.Forward.Fan.Root

namespace Bridge.Emit.Fixed.Tuning
open SingleCut
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
variable (s : Tuning) (I : Input)

theorem root_contacts : s.ContactAt I (· < 3) := by
  intro M b a j _ z i hi l hl ne split u v eq small
  exact Bridge.Forward.Fan.Root.contacts z (Bridge.Forward.Fan.routed I.2 b a j)
    (s.fine I) rfl (Bridge.Forward.Fan.Root.budget s I) (s.patch_scale I) hi hl ne split u v eq small

theorem patch_clear : s.ForwardPatch I :=
  s.patch_of_contacts I (s.root_contacts I) (s.internal_contacts I)

theorem forward_of_exterior (mixed : s.ForwardMixed I) (ext : s.ForwardExterior I) :
    s.Forward I :=
  s.of_axes I (s.patch_clear I) mixed ext

end
end Bridge.Emit.Fixed.Tuning
