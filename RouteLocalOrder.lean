import RouteLocalRigidity
import ConvexUnfolding.Development.MaskTreeBridge
import ConvexUnfolding.Nets.Strong.StrongTarget

namespace NetSpace.LocalRigidity
open Lean.Grind Std ConvexUnfolding
open TriangleSemantics RationalTreeDevelopment SpatialDevelopmentCertificate
open MaskAdapter MaskPermutation DeterministicTreeChecker SectionI.Strong

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {m : Mesh} {mask : List Bool} {z : List Visit}

theorem ordered_forall (hr : RouteValid m mask z) (P Q : Nat → Nat → Prop)
    (each : ∀ i j, i < z.length → j < z.length →
      (P i j ↔ Q (visitAt z i).source (visitAt z j).source)) :
    (∀ i j, i < (records m z).length → j < (records m z).length → i ≠ j → P i j) ↔
    (∀ i j, i < m.faces.length → j < m.faces.length → i ≠ j → Q i j) := by
  have back := hr.2.2.2.2.2.2.1
  have fwd := hr.2.2.2.2.2.2.2.1
  have len : (records m z).length = z.length := by simp
  rw [len]
  constructor
  · intro h i j hi hj ne
    obtain ⟨bi,si⟩ := fwd i hi
    obtain ⟨bj,sj⟩ := fwd j hj
    have ij : sourceToOrder z i ≠ sourceToOrder z j :=
      fun eq => ne (by rw [← si,← sj,eq])
    have both := (each _ _ bi bj).mp (h _ _ bi bj ij)
    rwa [si,sj] at both
  · intro h i j hi hj ne
    exact (each _ _ hi hj).mpr (h _ _ (back i hi).1 (back j hj).1
      (fun eq => ne (route_source_injective _ _ _ hr i j hi hj eq)))

theorem ordered_disjoint (hr : RouteValid m mask z) (q : Nat → Triangle K) :
    PairwiseDisjoint (records m z).length (orderedLayout z q) ↔ PairwiseDisjoint m.faces.length q :=
  ordered_forall hr (fun i j => InteriorsDisjoint (orderedLayout z q i) (orderedLayout z q j))
    (fun f g => InteriorsDisjoint (q f) (q g)) (fun _ _ _ _ => disjoint_permute _ _ _ _)

theorem ordered_develops (hr : RouteValid m mask z) (q : Nat → Triangle K)
    (dev : ∀ i, i < m.faces.length → Develops (q i) (faceAt m i).triangle) :
    ∀ i, i < (records m z).length → Develops (orderedLayout z q i) (face (records m z) i) := by
  intro i hi
  have lt : i < z.length := by simpa using hi
  rw [face_record m z i lt]
  exact develops_permute _ _ _ (dev _ (hr.2.2.2.2.2.2.1 i lt).1)

theorem ordered_along (hr : RouteValid m mask z) (q : Nat → Triangle K)
    (localDis : ∀ i j, i < m.faces.length → j < m.faces.length → Adjacent m mask i j →
      InteriorsDisjoint (q i) (q j)) : Along (records m z) (orderedLayout z q) := by
  intro i pos hi
  have lt : i < z.length := by simpa using hi
  have step := hr.2.2.2.2.2.2.2.2.1 i pos lt
  have back := hr.2.2.2.2.2.2.1
  rw [parent_record m z i lt]
  exact (disjoint_permute _ _ _ _).mpr (localDis _ _
    (back _ (Nat.lt_trans step.1 lt)).1 (back _ lt).1 (link_adjacent _ _ _ _ step))

theorem geometric_local (hm : MeshValid m) (hr : RouteValid m mask z) (q : Nat → Triangle K)
    (tree : MaskGlued m mask q)
    (dev : ∀ i, i < m.faces.length → Develops (q i) (faceAt m i).triangle)
    (localDis : ∀ i j, i < m.faces.length → j < m.faces.length → Adjacent m mask i j →
      InteriorsDisjoint (q i) (q j)) :
    Geometric (K := K) m mask ↔ PairwiseDisjoint m.faces.length q := by
  constructor
  · intro h
    obtain ⟨t,ht,mt,dt⟩ := (records_geometric_iff _ _ _ hr).mpr h
    have good := records_valid _ _ _ hm hr
    have along : Along (records m z) t := by
      intro i pos hi
      have less := (ht i pos hi).1
      exact dt _ _ (Nat.lt_trans less hi) hi (Nat.ne_of_lt less)
    have move := transfer good _ t ((maskGlued_iff_tree _ _ _ hr q).mp tree) ht
      (ordered_develops hr q dev) mt (ordered_along hr q localDis) along
    exact (ordered_disjoint hr q).mp (move.2.2.mpr dt)
  · exact fun h => ⟨q,tree,dev,h⟩

theorem contact_local (hm : MeshValid m) (hr : RouteValid m mask (traversal m mask))
    (q : Nat → Triangle K) (tree : MaskGlued m mask q)
    (dev : ∀ i, i < m.faces.length → Develops (q i) (faceAt m i).triangle)
    (pd : PairwiseDisjoint m.faces.length q) :
    StrongTarget.StrongDevelopment (K := K) m mask ↔
    StrongTreeChecker.StrongContact (records m (traversal m mask)) (orderedLayout (traversal m mask) q) := by
  have ht := (maskGlued_iff_tree _ _ _ hr q).mp tree
  have hd := ordered_develops hr q dev
  have hp := (ordered_disjoint hr q).mpr pd
  constructor
  · exact fun h => h _ ht hd hp
  · intro contact
    have hs := (StrongTreeChecker.check_correct (K := K) (records m (traversal m mask))).mpr
      ⟨records_valid _ _ _ hm hr,_,ht,hd,hp,contact⟩
    exact ((StrongTreeChecker.check_correct_forall (K := K) _).mp hs).2

end NetSpace.LocalRigidity
