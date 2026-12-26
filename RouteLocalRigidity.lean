import ConvexUnfolding.Development.DeterministicTreeChecker

namespace NetSpace.LocalRigidity
open Lean.Grind Std ConvexUnfolding
open TriangleSemantics PlaneRigidity AffineNormalization RationalTreeDevelopment
open RationalDevelopmentCertificate SpatialDevelopmentCertificate CanonicalTreeUnfolding
open DeterministicTreeChecker

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private def pair {α : Type u} (s t : α) (i : Nat) := if i = 0 then s else t

private theorem split_pair {α : Type u} {β : Type v} (P : α → β → Prop)
    {s t : α} {a b : β} (hs : P s a) (ht : P t b) :
    ∀ i, i < 2 → P (pair s t i) (pair a b i) := by
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact hs
  · exact ht

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem both {s t : Triangle K} (dis : InteriorsDisjoint s t) :
    PairwiseDisjoint 2 (pair s t) := by
  intro i j hi hj ne
  rcases (show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact dis
  · exact fun p h => dis p h.symm

omit [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem single_link {s t : Triangle K} {l r : Fin 3}
    (h : t.a = corner s l ∧ t.b = corner s r) :
    TreeGlued 2 (fun _ => 0) (fun _ => l) (fun _ => r) (pair s t) := by
  intro i h₁ h₂
  have : i = 1 := by omega
  subst i
  exact ⟨h₁,h⟩

def Along (s : Input) (q : Nat → Triangle K) :=
  ∀ i, 0 < i → i < s.length → InteriorsDisjoint (q (parent s i)) (q i)

private def metric (s : Input) (i : Nat) := spatialData (face s i) (area s i)

private theorem regular {s : Input} {t : Triangle K} (hs : InputValid s) {i : Nat}
    (hi : i < s.length) (m : Realizes t (metric s i)) : Nondegenerate t := by
  have cert := (hs.2.1 i hi).2
  exact metric_nondegenerate _ _ (spatialData_valid _ _ cert) cert.1 m

private theorem fixed_root {s : Input} (hs : InputValid s) (q t : Nat → Triangle K)
    (eq : q 0 = t 0)
    (hq : TreeGlued s.length (parent s) (left s) (right s) q)
    (ht : TreeGlued s.length (parent s) (left s) (right s) t)
    (mq : ∀ i, i < s.length → Realizes (q i) (metric s i))
    (mt : ∀ i, i < s.length → Realizes (t i) (metric s i))
    (dq : Along s q) (dt : Along s t) : ∀ i, i < s.length → q i = t i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases z : i = 0
    · subst i; exact eq
    have pos := Nat.pos_of_ne_zero z
    have link := hs.2.2 i pos hi
    have below := Nat.lt_trans link.1 hi
    have bothReg (r : Nat → Triangle K) (mr : ∀ j, j < s.length → Realizes (r j) (metric s j)) :
        ∀ j, j < 2 → Nondegenerate (pair (r (parent s i)) (r i) j) := by
      intro j hj
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact regular hs below (mr _ below)
      · exact regular hs hi (mr i hi)
    exact rooted_tree_unique 2 (fun _ => 0) (fun _ => left s i) (fun _ => right s i)
      (pair (q (parent s i)) (q i)) (pair (t (parent s i)) (t i))
      (pair (metric s (parent s i)) (metric s i)) (ih _ link.1 below)
      (single_link (hq i pos hi).2) (single_link (ht i pos hi).2)
      (fun _ _ _ => link.2.1)
      (split_pair Realizes (mq _ below) (mq _ hi)) (split_pair Realizes (mt _ below) (mt _ hi))
      (bothReg q mq) (bothReg t mt) (both (dq i pos hi)) (both (dt i pos hi)) 1 (by decide)

theorem transfer {s : Input} (hs : InputValid s) (q t : Nat → Triangle K)
    (hq : TreeGlued s.length (parent s) (left s) (right s) q)
    (ht : TreeGlued s.length (parent s) (left s) (right s) t)
    (mq : ∀ i, i < s.length → Develops (q i) (face s i))
    (mt : ∀ i, i < s.length → Develops (t i) (face s i))
    (dq : Along s q) (dt : Along s t) :
    (∀ i, i < s.length → q i = mapTriangle (normalize (t 0) (q 0)) (t i)) ∧
    (∀ x y, sq (sub (normalize (t 0) (q 0) x) (normalize (t 0) (q 0) y)) = sq (sub x y)) ∧
    (PairwiseDisjoint s.length q ↔ PairwiseDisjoint s.length t) := by
  have gq (i) (hi : i < s.length) : Realizes (q i) (metric s i) :=
    develops_realizes _ _ _ (mq i hi)
  have gt (i) (hi : i < s.length) : Realizes (t i) (metric s i) :=
    develops_realizes _ _ _ (mt i hi)
  have reg := regular hs hs.1 (gt 0 hs.1)
  have gram := realizes_rootGram _ _ _ (gt 0 hs.1) (gq 0 hs.1)
  let image := fun i => mapTriangle (normalize (t 0) (q 0)) (t i)
  have dist (i j) : InteriorsDisjoint (image i) (image j) ↔ InteriorsDisjoint (t i) (t j) :=
    normalize_disjoint _ _ _ _ reg gram
  have same := fixed_root hs q image (normalize_root _ _ reg gram).symm hq
    (tree_map _ _ _ _ _ _ ht) gq
    (fun i hi => realizes_normalize _ _ _ _ reg gram (gt i hi)) dq
    (fun i pos hi => (dist _ _).mpr (dt i pos hi))
  refine ⟨same,normalize_squared_distance _ _ reg gram,?_⟩
  unfold PairwiseDisjoint
  exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hi =>
    forall_congr' fun hj => forall_congr' fun _ => by rw [same i hi,same j hj]; exact dist i j

end NetSpace.LocalRigidity
