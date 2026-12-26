import Bridge.Obstruction
import ConvexUnfolding.Development.AffineNormalization
import ConvexUnfolding.Development.MaskPermutation

namespace Bridge.LocalView

open ConvexUnfolding MaskAdapter TriangleSemantics MaskPermutation AffineNormalization
open ConvexUnfolding.SectionI.H1Cert

def Witness (n : Nat) (Y : Nat → Triangle Rat) : Prop :=
  ∃ i j : Nat, ∃ p : Point Rat, i < n ∧ j < n ∧ i ≠ j ∧
    Interior (Y i) p ∧ Interior (Y j) p

structure Index (M : Mesh) (n : Nat) where
  num : Nat → Nat
  lt : ∀ i, i < n → num i < M.faces.length
  inject : ∀ i j, i < n → j < n → num i = num j → i = j

variable {M : Mesh} {n : Nat} {q Y : Nat → Triangle Rat}

theorem Index.back (I : Index M n) (ord : Nat → Order) (A : Point Rat → Point Rat)
    (aff : PreservesCombinations A) (inj : ∀ x y, A x = A y → x = y)
    (view : ∀ i, i < n → Y i = permute (ord i) (mapTriangle A (q (I.num i))))
    (hit : Witness n Y) : Collision M q := by
  obtain ⟨i, j, z, hi, hj, ne, left, right⟩ := hit
  rw [view i hi, interior_permute, interior_map A aff] at left
  rw [view j hj, interior_permute, interior_map A aff] at right
  obtain ⟨x, hx, ex⟩ := left
  obtain ⟨y, hy, ey⟩ := right
  have same := inj x y (ex.trans ey.symm)
  exact ⟨I.num i, I.num j, I.lt _ hi, I.lt _ hj, fun e => ne (I.inject i j hi hj e),
    x, hx, same.symm ▸ hy⟩

theorem map_permute (A : Point Rat → Point Rat) (p : Order) (t : Triangle Rat) :
    mapTriangle A (permute p t) = permute p (mapTriangle A t) := by
  cases p <;> rfl

theorem Index.mapBack (I : Index M n) (ord : Nat → Order) (A : Point Rat → Point Rat)
    (aff : PreservesCombinations A) (inj : ∀ x y, A x = A y → x = y)
    (view : ∀ i, i < n → Y i = mapTriangle A (permute (ord i) (q (I.num i))))
    (hit : Witness n Y) : Collision M q :=
  I.back ord A aff inj (fun i hi => (view i hi).trans (map_permute _ _ _)) hit

theorem Index.normalized (I : Index M n) (ord : Nat → Order) (s t : Triangle Rat)
    (nd : orient s.a s.b s.c ≠ 0) (gram : RootGram s t)
    (view : ∀ i, i < n →
      Y i = permute (ord i) (mapTriangle (normalize s t) (q (I.num i))))
    (hit : Witness n Y) : Collision M q :=
  I.back ord (normalize s t) (normalize_combination s t)
    (normalize_injective s t nd gram) view hit

theorem Index.reordered (I : Index M n) (ord : Nat → Order)
    (view : ∀ i, i < n → Y i = permute (ord i) (q (I.num i)))
    (hit : Witness n Y) : Collision M q :=
  I.back ord id (fun _ _ _ _ _ => rfl) (fun _ _ eq => eq) view hit

def guardFace (i : Nat) := templateFaces.getD i (0,0,0)

theorem guard_mem (i : Nat) (hi : i < templateFaces.length) :
    guardFace i ∈ templateFaces := by
  rw [guardFace, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

private theorem uniqueFaces : templateFaces.Nodup := by decide +kernel

theorem guard_inj (i j : Nat) (hi : i < templateFaces.length) (hj : j < templateFaces.length)
    (eq : guardFace i = guardFace j) : i = j := by
  simp only [guardFace, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.getD_some] at eq
  have nd := List.pairwise_iff_getElem.mp uniqueFaces
  by_cases lt : i < j
  · exact (nd i j hi hj lt eq).elim
  by_cases gt : j < i
  · exact (nd j i hj hi gt eq.symm).elim
  omega

def guardIndex {r : Block} (c : Obstruction.Copy M r)
    (bounds : ∀ i ∈ r.faces, i < M.faces.length) : Index M templateFaces.length where
  num i := c.num (guardFace i)
  lt i hi := bounds _ ((c.cover _).mpr ⟨_, guard_mem i hi, rfl⟩)
  inject i j hi hj eq := guard_inj i j hi hj (c.inj _ _ (guard_mem i hi) (guard_mem j hj) eq)

end Bridge.LocalView
