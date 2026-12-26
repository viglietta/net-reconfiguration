import Bridge.ChainRootData
import ConvexUnfolding.Nets.Tables.BeforeD2RootCandidateFaces

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Fib.CT
open SectionH.CountingExterior.ExteriorMesh
open SectionJ.Labels (labelAt)
open SectionC.DyadicBounds SingleCut

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {p q : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} {H : Nat → Rat} {Lay : Nat → Triangle Rat}

def unfix (d : Problem ι) (z : Nat) := if z < 3 then z else z - Padded.count d

theorem unfix_fixed (d : Problem ι) (z : Nat) : unfix d (fixed d z) = z := by
  rw [unfix,fixed_value]
  split
  · rfl
  · split <;> omega

theorem fixed_small (d : Problem ι) {c : Nat} (hc : c < 3) : fixed d c = c := by
  rw [fixed_value,ite_eq_left hc]

theorem fixed_xy (d : Problem ι) (p q : Nat) (H : Nat → Rat) (z : Nat) :
    Holonomy.pos (points d p q H) (fixed d z) = G4.pt z :=
  fixed_projection d p q ⟨fun _ => ⟨0,0,0⟩,fun _ => [],fun _ _ => 0,fun _ _ => (0,0)⟩ H z

variable (reg : RegisteredPatch.Body D M (Sequence.flags d) id)

def outerAddr (mask : List Bool) (i : Nat) :=
  sourceToOrder (traversal M mask) (reg.join.face i)

def exteriorLookup (mask : List Bool) (x y : Nat) :=
  outerAddr reg mask (DF.lfE (unfix d x) (unfix d y))

def Upper (mask : List Bool) (p q : Nat) (H : Nat → Rat) (Lay : Nat → Triangle Rat) :=
  ∀ i, i < 561 → ∀ k,
    let j := outerAddr reg mask i
    corner (Lay j) k = Holonomy.pos (points d p q H) (labs D M mask j k)

theorem exterior_lookup (mask : List Bool) (H : Nat → Rat) (V : Nat → Fin 3 → Point Rat)
    (external : Nat → List Nat) {a b : Nat} (edge : 3 ≤ a ∨ 3 ≤ b) :
    lf d D M mask (table d H V external (exteriorLookup reg mask)) (fixed d a) (fixed d b) =
      outerAddr reg mask (DF.lfE a b) := by
  have large : 3+Padded.count d ≤ fixed d a ∨ 3+Padded.count d ≤ fixed d b := by
    rw [fixed_value,fixed_value]
    split <;> split <;> omega
  rw [outside_lookup D M mask large]
  change outerAddr reg mask (DF.lfE (unfix d (fixed d a)) (unfix d (fixed d b))) = _
  rw [unfix_fixed,unfix_fixed]

variable (route : RouteValid M mask (traversal M mask))
include reg route

theorem outer_bound (i : Nat) (hi : i < 1797) : outerAddr reg mask i < trF M mask :=
  GuardTree.limit route _ (ExteriorRoute.face_bound reg.join reg.attachment i hi)

theorem outer_inj {i j : Nat} (hi : i < 1797) (hj : j < 1797)
    (e : outerAddr reg mask i = outerAddr reg mask j) : i = j := by
  have read (x : Nat) (hx : x < 1797) :=
    (route.2.2.2.2.2.2.2.1 _ (ExteriorRoute.face_bound reg.join reg.attachment x hx)).2
  have r := read i hi
  unfold outerAddr at e
  rw [e] at r
  exact ExteriorRoute.face_inj reg.join reg.attachment hi hj (r.symm.trans (read j hj))

theorem outer_order (i : Nat) (hi : i < 1797) :
    ∃ o : Fin 3 → Fin 3, (∀ a b, o a = o b → a = b) ∧
      ∀ a, labs D M mask (outerAddr reg mask i) (o a) = fixed d (labelAt (F0 i) a) := by
  obtain ⟨u,hu⟩ := GuardOrder.external reg i hi
  let v := (visitAt (traversal M mask) (outerAddr reg mask i)).order
  refine ⟨fun a => v.inverse.index (u.index a),?_,fun a => ?_⟩
  · intro a b e
    have z := congrArg v.index e
    simp only [inverse_index] at z
    have eq := congrArg u.inverse.index z
    rwa [index_inverse,index_inverse] at eq
  · exact (GuardTree.name reg.mesh route _ (ExteriorRoute.face_bound reg.join reg.attachment i hi)
      (u.index a)).trans (hu a)

end
end Bridge.Chain.Cuts
