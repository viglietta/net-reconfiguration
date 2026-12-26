import Bridge.ChainRegistered
import ConvexUnfolding.Nets.Labels.Endpoints
import ConvexUnfolding.Nets.Strong.BodyFacets

namespace Bridge.Chain.Registered
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.RT
open ConvexUnfolding.BinaryTarget (Data FacetLabel points pointAt)
open ConvexUnfolding.SectionJ.Labels (labelOfData label_of_point)
open Strong.BodyFacets (labAt corner_label labAt_lt)

variable {D : Data} {M : Mesh} {mask : List Bool}
  (parsed : BinaryTarget.meshFromData D = some M)
  (route : RouteValid M mask (traversal M mask))
include parsed route

omit parsed route in
private theorem read_entry (f : FacetLabel) (k : Fin 3) :
    entry f k = labAt f k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

theorem physical (i : Nat) (hi : i < trF M mask) (k : Fin 3) :
    raw D M mask i k < (points D).length ∧
    spatialCorner (DeterministicTreeChecker.face (trIn M mask) i) k =
      pointAt (points D) (raw D M mask i k) := by
  rw [trF_eq] at hi
  have bound := (route.2.2.2.2.2.2.1 i hi).1
  rw [raw,read_entry,stored]
  refine ⟨labAt_lt D M parsed _ bound _,?_⟩
  rw [trIn,face_record _ _ _ hi,spatialCorner_spatial,corner_label D M parsed _ bound]

theorem label_exact (ρ : Nat → Nat) (i : Nat) (hi : i < trF M mask) (k : Fin 3) :
    label D M mask ρ i k = labT (undo ρ ∘ labelOfData D) M mask i k := by
  obtain ⟨bound,eq⟩ := physical parsed route i hi k
  rw [label,labT,Function.comp_apply,eq,label_of_point _ _ parsed _ bound]

theorem label_exact_id (i : Nat) (hi : i < trF M mask) (k : Fin 3) :
    label D M mask id i k = labT (labelOfData D) M mask i k := by
  obtain ⟨bound,eq⟩ := physical parsed route i hi k
  have undo_id (n : Nat) : undo id n = n := left_inverse (ρ:=id) (fun h => h) _
  rw [label,undo_id,labT,eq,label_of_point _ _ parsed _ bound]

theorem velocity (V : Nat → Fin 3 → Point Rat) (i : Nat) (hi : i < trF M mask) (v : Nat) :
    uOf (label D M mask id) V i v = uOf (labT (labelOfData D) M mask) V i v := by
  simp only [uOf,label_exact_id parsed route i hi]

end Bridge.Chain.Registered
