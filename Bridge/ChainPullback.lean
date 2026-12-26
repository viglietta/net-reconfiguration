import Bridge.ChainInverse

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding AffineNormalization
open RationalDevelopmentCertificate ConnectedDevelopment
open SectionI SectionI.TheoremT SectionI.PropW SectionI.Fib.CT
open SectionJ.Fib (RefTreeGeometry)
open SectionJ.Development
open BinaryTarget (Data)
open Patch ColumnFaces SingleCut
open DeterministicTreeChecker (parent left right)

noncomputable section
set_option maxHeartbeats 600000
variable {ι : Type} {d : Problem ι} {p q L : Nat} {D : Data} {M : Mesh}
  {mask : List Bool}

def table (d : Problem ι) (H : Nat → Rat) (V : Nat → Fin 3 → Point Rat)
    (external : Nat → List Nat) (fallback : Nat → Nat → Nat) : Table :=
  ⟨footprint d H, external, fallback, V⟩

structure InFrame (d : Problem ι) (D : Data) (M : Mesh) (mask : List Bool)
    (p q : Nat) (H : Nat → Rat)
    (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (c B : Rat) : Prop where
  actual : Unfolding (trIn M mask) X
  reference : RefTreeGeometry (trIn M mask) (GuardTree.flat D M mask (points d p q H)) Lay
  field : FirstOrderField (trF M mask) (parent (trIn M mask)) (left (trIn M mask))
    (right (trIn M mask)) Lay (GuardTree.height D M mask (points d p q H)) V
  bound : CornerBounds.Bounds (trF M mask) X Lay V c (c*c*B) B B
  exact_corner : ∀ f ∈ faces (Sequence.flags d), ∀ k,
    let i := addr D M mask f
    corner (Lay i) k = GuardTree.flat D M mask (points d p q H) i k
  strain : ∀ external fallback,
    Local d D M mask p q (table d H V external fallback)

theorem pullback (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    (conn : Joined reg mask) (H : Nat → Rat)
    (k : GuardTree.Certificate D M mask (points d p q H)) :
    ∃ X Lay V, InFrame d D M mask p q H X Lay V k.t (shifted k.B) := by
  let f : Column.Triangle := (1,2,3)
  let s := sketch d p q f
  have hf : f ∈ faces (Sequence.flags d) := by simp [faces,f]
  obtain ⟨nd,t,gram,position⟩ := placement reg route fine conn H k.L k.reference
  have atAnchor : n1 s.a ≤ 1 := by
    change n1 (Faces.xy (vertex d p q 1)) ≤ 1
    rw [Patch.right]
    decide +kernel
  have mapped : n1 t.a ≤ k.B := by
    let i := addr D M mask f
    obtain ⟨hi,_,_⟩ := Registered.source reg route f hf
    obtain ⟨j,lab⟩ := Registered.represented reg route f hf 0
    rw [Registered.label_exact_id reg.mesh route _ hi] at lab
    have first : GuardTree.flat D M mask (points d p q H) i j = s.a := by
      change GuardTransfer.xy (points d p q H) (labs D M mask i j) = _
      rw [show labs D M mask i j = ids f 0 from lab]
      exact inside d p q H ((face_iff _ _).mp hf) 0
    have a := position f hf j
    change corner (k.L i) j = normalize s t (GuardTree.flat D M mask (points d p q H) i j) at a
    rw [first,show normalize s t s.a = t.a from congrArg Triangle.a (normalize_root s t nd gram)] at a
    rw [← a]
    exact k.bound.here _ hi _
  have raw := firstOrder_pullback s t nd gram _ _ _ _ _ _ _ k.field
  have exact_corner (g : Column.Triangle) (hg : g ∈ faces (Sequence.flags d)) (j : Fin 3) :
      let i := addr D M mask g
      corner (inverseLayout s t k.L i) j = GuardTree.flat D M mask (points d p q H) i j := by
    intro i
    have eq : corner (k.L i) j = normalize s t (GuardTree.flat D M mask (points d p q H) i j) :=
      position g hg j
    rw [inverseLayout,corner_map,eq,inversePoint_normalize _ _ nd gram]
  refine ⟨_,_,_,unfolding_pullback s t nd gram _ _ k.actual,
    refGeometry_pullback s t nd gram _ _ _ k.reference,raw,
    inverse_bounds s t nd gram atAnchor mapped k.bound,exact_corner,?_⟩
  intro external fallback
  exact of_strain reg route _ _ raw.2 (fun g hg j => ⟨exact_corner g hg j,rfl⟩)

end
end Bridge.Chain.Cuts
