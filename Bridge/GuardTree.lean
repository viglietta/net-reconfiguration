import Bridge.GuardTransfer
import ConvexUnfolding.Nets.Fibers.ReferenceData
import ConvexUnfolding.Nets.Labels.Endpoints
import ConvexUnfolding.Nets.Obstruction.AssemblyView

namespace Bridge.GuardTree
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding RationalArea ConnectedDevelopment
open SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.RT SectionI.Fib.FwdA
open SectionJ.Labels (labelOfData label_of_point)
open SectionJ.Fib SectionJ.Development SectionC.DyadicBounds
open DeterministicTreeChecker (parent left right)
open GuardTransfer
noncomputable section
set_option maxHeartbeats 650000

abbrev labs (D : BinaryTarget.Data) := labT (labelOfData D)
abbrev flat (D : BinaryTarget.Data) (M : Mesh) (mask : List Bool) (P : Nat → Q3)
    (i : Nat) (k : Fin 3) := xy P (labs D M mask i k)
abbrev height (D : BinaryTarget.Data) (M : Mesh) (mask : List Bool) (P : Nat → Q3)
    (i : Nat) (k : Fin 3) := (P (labs D M mask i k)).z

structure Certificate (D : BinaryTarget.Data) (M : Mesh) (mask : List Bool) (P : Nat → Q3) where
  X : Nat → Triangle Rat
  L : Nat → Triangle Rat
  U : Nat → Fin 3 → Point Rat
  t : Rat
  B : Rat
  a : Nat
  d : Nat
  actual : Unfolding (trIn M mask) X
  reference : RefTreeGeometry (trIn M mask) (flat D M mask P) L
  field : FirstOrderField (trF M mask) (parent (trIn M mask)) (left (trIn M mask))
    (right (trIn M mask)) L (height D M mask P) U
  bound : CornerBounds.Bounds (trF M mask) X L U t (t*t*B) B B
  size : B ≤ power a
  small : t ≤ radius (a+a+d+10)

def restore (r : List Visit) (V : Nat → Fin 3 → Point Rat) (f : Nat) (k : Fin 3) :=
  V (sourceToOrder r f) ((visitAt r (sourceToOrder r f)).order.inverse.index k)

private theorem read_speed (U : Nat → Fin 3 → Point Rat) (i : Nat) (k : Fin 3) :
    corner (cornerTri U i) k = U i k := by
  rcases fin3_cases k with rfl|rfl|rfl <;> rfl

variable {D : BinaryTarget.Data} {M : Mesh} {mask : List Bool} {P : Nat → Q3}
  (parsed : BinaryTarget.meshFromData D = some M) (valid : MeshValid M)
  (route : RouteValid M mask (traversal M mask))

include route in
theorem limit (f : Nat) (hf : f < M.faces.length) :
    sourceToOrder (traversal M mask) f < trF M mask := by
  rw [trF_eq]
  exact (route.2.2.2.2.2.2.2.1 _ hf).1

include route parsed in
theorem name (f : Nat) (hf : f < M.faces.length) (k : Fin 3) :
    let r := traversal M mask
    labs D M mask (sourceToOrder r f) ((visitAt r (sourceToOrder r f)).order.inverse.index k) =
      GuardOrder.label D f k := by
  obtain ⟨bound,read⟩ := route.2.2.2.2.2.2.2.1 f hf
  dsimp only [labs,labT,trIn]
  rw [face_record _ _ _ bound,spatialCorner_spatial,read,inverse_index,
    Strong.BodyFacets.corner_label D M parsed f hf,label_of_point _ _ parsed _
      (Strong.BodyFacets.labAt_lt D M parsed f hf _)]
  rfl

include route in
theorem pull_bounds {X L : Nat → Triangle Rat} {U : Nat → Fin 3 → Point Rat} {t E R V : Rat}
    (bound : CornerBounds.Bounds (trF M mask) X L U t E R V) :
    CornerBounds.Bounds M.faces.length (originalLayout (traversal M mask) X)
      (originalLayout (traversal M mask) L) (restore (traversal M mask) U) t E R V := by
  refine ⟨bound.pos,bound.err,bound.rad,bound.vel,?_,?_,?_⟩
  · intro f hf k
    rw [originalLayout,originalLayout,corner_permute,corner_permute]
    exact bound.near _ (limit route f hf) _
  · intro f hf k
    rw [originalLayout,corner_permute]
    exact bound.here _ (limit route f hf) _
  · intro f hf k
    exact bound.speed _ (limit route f hf) _

include route in
theorem pull_glue {V : Nat → Fin 3 → Point Rat}
    (hp : ∀ i, 0 < i → i < trF M mask → parent (trIn M mask) i < i)
    (glue : FieldGlued (trF M mask) (parent (trIn M mask))
      (left (trIn M mask)) (right (trIn M mask)) V) :
    FieldGluedMask M mask (restore (traversal M mask) V) := by
  have g : MaskGlued M mask (originalLayout (traversal M mask) (cornerTri V)) := by
    apply (maskGlued_iff_tree _ _ _ route _).mpr
    intro i ip il
    have lt : i < (traversal M mask).length := by simpa only [records_length] using il
    have pi : parent (records M (traversal M mask)) i < i := hp i ip il
    rw [ordered_original M mask _ route _ i lt,
      ordered_original M mask _ route _ _ (Nat.lt_trans pi lt)]
    obtain ⟨u,v⟩ := glue i ip il
    exact ⟨pi,u.trans (read_speed V _ _).symm,v.trans (read_speed V _ _).symm⟩
  intro e he bit
  have live := g e he bit
  simp only [originalLayout,corner_permute,read_speed] at live
  exact live

namespace Certificate
variable (k : Certificate D M mask P)
include valid route

def physical : Disk.Corners M mask where
  X := originalLayout (traversal M mask) k.X
  L := originalLayout (traversal M mask) k.L
  U := restore (traversal M mask) k.U
  t := k.t
  B := k.B
  a := k.a
  d := k.d
  realized := SectionJ.AssemblyView.original_mask_unfolding M mask valid route k.X k.actual
  bound := pull_bounds route k.bound
  size := k.size
  small := k.small

include parsed in
theorem global_data : Global D P (physical valid route k) := by
  obtain ⟨g,sep⟩ := original_tree_geometry M mask _ valid route k.L k.reference.1 k.reference.2.2
  refine ⟨g,sep,?_,pull_glue route (fun i hi hi' => (k.reference.1 i hi hi').1) k.field.1,?_⟩
  · intro f hf x y
    simp only [physical,originalLayout,corner_permute]
    rw [← name parsed route f hf x,← name parsed route f hf y]
    exact k.reference.2.1 _ (limit route f hf) _ _
  · intro f hf x y
    simp only [physical,originalLayout,corner_permute]
    rw [← name parsed route f hf x,← name parsed route f hf y]
    exact k.field.2 _ (limit route f hf) _ _

end Certificate

theorem corners_match {n : Nat} {flags : List Bool} (p : RegisteredPatch.Body D M flags id)
    (a : ExteriorRoute.Attach p.join) (H : Nat) (I : SingleCut.Instance n)
    (ref : Reference flags (ExteriorFrame.frame p.join).N H I P)
    (all : ∀ mask, MeshValid M → RouteValid M mask (traversal M mask) →
      ∃ k : Certificate D M mask P, Disk.digits (2 * Padded.count I.problem) ≤ k.d) :
    FixedReference.CornersMatch H I p.join a := by
  apply GuardTransfer.corners_match p a H I ref
  intro mask valid route
  obtain ⟨k,big⟩ := all mask valid route
  exact ⟨k.physical valid route,k.global_data p.mesh valid route,big⟩

end
end Bridge.GuardTree
