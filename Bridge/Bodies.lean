import Bridge.HullTransfer
import Bridge.Assembled

namespace Bridge.Assembled
open ConvexUnfolding BinaryTarget MaskAdapter SectionI Val RationalArea
open SingleCut
open HullLabels HullTriangles

variable {n : Nat} (I : Instance n)
    {ref phys : List Q3} {C A k : Nat}
    {inner : Bridge.Column.Triangle → Rat} {outer : Nat → Rat}

theorem of_points (near : HullTransfer.Close ref phys C A k)
    (length : ref.length = vertices (Sequence.flags I.problem))
    (supports : Supports (Sequence.flags I.problem) ref)
    (areas : Areas (Sequence.flags I.problem) phys inner outer)
    (proofs : let flags := Sequence.flags I.problem
              let table := area flags inner outer
              let raw := HullBody.data flags phys table
              ∀ {M : Mesh} (p : RegisteredPatch.Body raw M flags id),
                Nonempty (Geometry I (HullBody.word flags phys table) p.join p.attachment)) :
    Nonempty (Data I (HullBody.word (Sequence.flags I.problem) phys
      (area (Sequence.flags I.problem) inner outer))) := by
  obtain ⟨M,_,body⟩ := near.accepted length supports areas
  obtain ⟨geom⟩ := proofs body
  exact ⟨⟨_, HullBody.parsed _ _ _, M, body, geom⟩⟩

end Bridge.Assembled
