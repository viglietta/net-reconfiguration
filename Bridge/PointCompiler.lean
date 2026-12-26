import Bridge.EmitBody
import Bridge.Bodies

namespace Bridge.Assembled
open ConvexUnfolding BinaryTarget MaskAdapter SectionI Val RationalArea
open SingleCut Complexity HullLabels HullTriangles
variable {n : Nat} (I : Instance n)

structure Physical (encoded : Complexity.Word) where
  ref : List Q3
  phys : List Q3
  prints : encoded = Emit.points phys
  C : Nat
  A : Nat
  k : Nat
  near : HullTransfer.Close ref phys C A k
  length : ref.length = vertices (Sequence.flags I.problem)
  supports : Supports (Sequence.flags I.problem) ref
  inner : Bridge.Column.Triangle → Rat
  outer : Nat → Rat
  areas : Areas (Sequence.flags I.problem) phys inner outer
  geometry : let flags := Sequence.flags I.problem
             let table := area flags inner outer
             let raw := HullBody.data flags phys table
             ∀ {M : Mesh} (p : RegisteredPatch.Body raw M flags id),
               Nonempty (Geometry I (HullBody.word flags phys table) p.join p.attachment)

theorem from_points {encoded : Complexity.Word} (data : Physical I encoded) :
    Nonempty (Data I (Emit.Facet.mesh encoded)) := by
  have h := HullTriangles.geometry _ _ _ _ (data.near.same.trans data.length)
    (data.near.supports data.length data.supports) data.areas
  rw [data.prints,Emit.Facet.hull_spec h]
  exact of_points I data.near data.length data.supports data.areas data.geometry

def PointConstruction : Prop :=
  ∃ points : Complexity.Word → Complexity.Word, PolyTime points ∧
    ∀ G : NCLGraph.Graph, Nonempty (Physical G.I (points G.word))

end Bridge.Assembled
