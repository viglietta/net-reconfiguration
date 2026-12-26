module

public import ConvexUnfolding.Nets.PropW.Expansion
public import ConvexUnfolding.Development.CanonicalTreeUnfolding

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, step (ii): developments of triangle trees as products of shape ratios

Module `ConvexUnfolding.Nets.PropW.Development`, namespace `ConvexUnfolding.SectionI.PropW`.

A rational, angle-free form of the Taylor lemma and of
the comparison lemma for nearby triangle trees (Lemma 11 = FHT T3), for the inherited development `CanonicalTreeUnfolding.placeChild` / `canonicalPrefix` (the candidate of
`DeterministicTreeChecker.check`, hence of `MaskAdapter.check` and `Ext.x2`).

Points of `ℚ²` are complex numbers (`cmul`, module `ConvexUnfolding.Nets.PropW.Expansion`). A planar triangle `t`
*has ratio* `z` if `t.c = t.a + z·(t.b − t.a)`.

Proved:

* `placeChild_ratio`: the literal child computed by `placeChild` has ratio
  `placeRatio = (g/s, ±δ/s)` (`g` the stored spatial dot product, `δ` the positive stored doubled
  area, `s` the squared developed hinge length, sign opposite to the parent's third corner);
* `corner_ratio`, `edge_ratio`: corner `i` is `a + cornerZ z i · (b − a)` and every directed edge
  `corner r − corner l` is `edgeFactor z l r · (b − a)`;
* `hinge_recurrence`: in any `TreeGlued` layout whose faces have ratios `z i`, the hinge vector
  `h i = (q i).b − (q i).a` satisfies `h i = edgeFactor (z (parent i)) (left i) (right i) · h (parent i)`;
* `anc`, `anc_fuel`: the ancestor list of a face (fuel-independent);
* **`hinge_product`** (comparison of two developments of the same tree, division-free): if two
  hinge systems satisfy the recurrence with factors `w`, `w'` and `w' j = w j · (1 + δ j)`, then
  `h' i · h 0 = h i · h' 0 · Π_{j ∈ anc i} (1 + δ j)`;
* **`hinge_expansion`**: hence, with `S = Σ_{j ∈ anc i} n1 (δ j) ≤ 1`,
  `n1 (h' i · h 0 − h i · h' 0 − h i · h' 0 · Σ δ j) ≤ n1 (h i · h' 0) · S²`;
  i.e. after the root normalisation `p ↦ p · h 0 / h' 0` every developed hinge vector equals
  its reference value times `1 + Σ δ` up to a relative error `S²` — additive, not multiplicative,
  in the number of faces (the content of the prose's angle bookkeeping);
* **`hinge_taylor`**: the Taylor form: if `δ j = t ζ j + ρ j` with `n1 (ζ j) ≤ Z`, `n1 (ρ j) ≤ B`
  and face `i` has at most `D` ancestors with `D (t Z + B) ≤ 1`, then
  `n1 (h' i · h 0 − h i · h' 0 − t · h i · h' 0 · Σ ζ j) ≤ n1 (h i · h' 0) · ((D (t Z + B))² + D B)`
  (with `B = O(t²)` this is the prose's `X_f = p + t U_f + O(t²)` for hinge vectors, the first-order
  field being `h i · Σ_{j ∈ anc i} ζ j`); helpers `nsum_map_le`, `csum_map_split`;
* **`corner_position`**: every corner `a` of face `i` is `(q 0).a + Σ_{j ∈ anc i}
  cornerZ (z (parent j)) (left j) · h (parent j)`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding

/-! ### Ratios of single triangles -/

/-- Corner offsets in units of the hinge edge: `0`, `1`, `z`. -/
def cornerZ (z : Point Rat) (i : Fin 3) : Point Rat :=
  if i.val=0 then (0,0) else if i.val=1 then one else z

/-- The directed edge `corner r − corner l` in units of the hinge edge. -/
def edgeFactor (z : Point Rat) (l r : Fin 3) : Point Rat := sub (cornerZ z r) (cornerZ z l)

/-- The apex of `t` is `t.a + z·(t.b − t.a)`. -/
def HasRatio (t : Triangle Rat) (z : Point Rat) : Prop := t.c=add t.a (cmul z (sub t.b t.a))

theorem corner_ratio (t : Triangle Rat) (z : Point Rat) (h : HasRatio t z) (i : Fin 3) :
    corner t i=add t.a (cmul (cornerZ z i) (sub t.b t.a)) := by
  have hi : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases hi with h0 | h1 | h2
  · simp only [corner, cornerZ, h0, ite_true]
    unfold add cmul hinge sub; apply Prod.ext <;> simp only [] <;> grind
  · simp only [corner, cornerZ, h1, ite_true, show (1:Nat)≠0 by decide, ite_false]
    unfold add cmul hinge sub one; apply Prod.ext <;> simp only [] <;> grind
  · simp only [corner, cornerZ, h2, show (2:Nat)≠0 by decide, show (2:Nat)≠1 by decide, ite_false]
    exact h

theorem edge_ratio (t : Triangle Rat) (z : Point Rat) (h : HasRatio t z) (l r : Fin 3) :
    sub (corner t r) (corner t l)=cmul (edgeFactor z l r) (sub t.b t.a) := by
  rw [corner_ratio t z h r, corner_ratio t z h l]
  unfold edgeFactor add sub cmul hinge
  apply Prod.ext <;> simp only [] <;> grind

/-- The ratio used by `placeChild`. -/
def placeRatio (parent : Triangle Rat) (l r : Fin 3) (d : MetricData) : Point Rat :=
  (d.p/sq (sub (corner parent r) (corner parent l)),
   (if 0<orient (corner parent l) (corner parent r) (corner parent (remaining l r))
     then -positiveDelta d.delta else positiveDelta d.delta)/sq (sub (corner parent r) (corner parent l)))

theorem placeChild_ratio (parent : Triangle Rat) (l r : Fin 3) (d : MetricData) :
    HasRatio (placeChild parent l r d) (placeRatio parent l r d) := by
  unfold HasRatio placeChild oppositeTip placeRatio cmul
  rfl

theorem placeChild_hinge (parent : Triangle Rat) (l r : Fin 3) (d : MetricData) :
    sub (placeChild parent l r d).b (placeChild parent l r d).a=sub (corner parent r) (corner parent l) := rfl

/-! ### Complex algebra -/

theorem cmul_comm (u v : Point Rat) : cmul u v=cmul v u := by
  unfold cmul hinge; apply Prod.ext <;> simp only [] <;> grind

theorem cmul_assoc (u v w : Point Rat) : cmul (cmul u v) w=cmul u (cmul v w) := by
  unfold cmul hinge; apply Prod.ext <;> simp only [] <;> grind

theorem cmul_one (u : Point Rat) : cmul u one=u := by
  unfold cmul hinge one; apply Prod.ext <;> simp only [] <;> grind

/-! ### Trees -/

/-- Hinge vector of a face. -/
def hingeVec (q : Nat → Triangle Rat) (i : Nat) : Point Rat := sub (q i).b (q i).a

theorem hinge_recurrence (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q : Nat → Triangle Rat) (z : Nat → Point Rat) (htree : TreeGlued F parent left right q)
    (hz : ∀ i, i<F → HasRatio (q i) (z i)) (i : Nat) (hi0 : 0<i) (hi : i<F) :
    hingeVec q i=cmul (edgeFactor (z (parent i)) (left i) (right i)) (hingeVec q (parent i)) := by
  obtain ⟨hp, ha, hb⟩ := htree i hi0 hi
  unfold hingeVec
  rw [ha, hb]
  exact edge_ratio _ _ (hz (parent i) (by omega)) _ _

/-- Ancestor list (the face itself first, the root excluded), with fuel. -/
def anc (parent : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, i => if i=0 then [] else i :: anc parent n (parent i)

theorem anc_fuel (parent : Nat → Nat) (hp : ∀ i, 0<i → parent i<i) :
    ∀ i n m, i≤n → i≤m → anc parent n i=anc parent m i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro n m hn hm
    cases n with
    | zero =>
      cases m with
      | zero => rfl
      | succ m =>
        have : i=0 := by omega
        subst this; simp [anc]
    | succ n =>
      cases m with
      | zero =>
        have : i=0 := by omega
        subst this; simp [anc]
      | succ m =>
        by_cases h0 : i=0
        · subst h0; simp [anc]
        · have hpi := hp i (by omega)
          simp only [anc, h0, ite_false]
          rw [ih (parent i) hpi n m (by omega) (by omega)]

theorem anc_succ (parent : Nat → Nat) (hp : ∀ i, 0<i → parent i<i) (i : Nat) (hi : 0<i) :
    anc parent i i=i :: anc parent (parent i) (parent i) := by
  obtain ⟨k, rfl⟩ : ∃ k, i=k+1 := ⟨i-1, by omega⟩
  simp only [anc, show k+1≠0 by omega, ite_false]
  rw [anc_fuel parent hp (parent (k+1)) k (parent (k+1)) (by have := hp (k+1) hi; omega) (Nat.le_refl _)]

theorem anc_zero (parent : Nat → Nat) : anc parent 0 0=[] := rfl

/-- **Comparison of two developments of one tree (division-free).** -/
theorem hinge_product (F : Nat) (parent : Nat → Nat) (hp : ∀ i, 0<i → parent i<i)
    (h h' w w' δ : Nat → Point Rat)
    (hrec : ∀ i, 0<i → i<F → h i=cmul (w i) (h (parent i)))
    (hrec' : ∀ i, 0<i → i<F → h' i=cmul (w' i) (h' (parent i)))
    (hw : ∀ i, 0<i → i<F → w' i=cmul (w i) (add one (δ i))) :
    ∀ i, i<F → cmul (h' i) (h 0)=cmul (cmul (h i) (h' 0)) (cprod1 ((anc parent i i).map δ)) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h0 : i=0
    · subst h0
      rw [anc_zero]
      show cmul (h' 0) (h 0)=cmul (cmul (h 0) (h' 0)) one
      rw [cmul_one, cmul_comm]
    · have hi0 : 0<i := by omega
      have hpi := hp i hi0
      have ihp := ih (parent i) hpi (by omega)
      rw [anc_succ parent hp i hi0, List.map_cons, cprod1_cons, hrec' i hi0 hi, hw i hi0 hi,
        hrec i hi0 hi]
      -- w(1+δ) h'p h0 = w hp h'0 (1+δ) Πp
      have e1 : cmul (cmul (cmul (w i) (add one (δ i))) (h' (parent i))) (h 0)=
          cmul (cmul (w i) (add one (δ i))) (cmul (h' (parent i)) (h 0)) := cmul_assoc _ _ _
      rw [e1, ihp]
      unfold cmul hinge add one
      apply Prod.ext <;> simp only [] <;> grind

/-- **Relative first-order expansion of developed hinge vectors.** -/
theorem hinge_expansion (F : Nat) (parent : Nat → Nat) (hp : ∀ i, 0<i → parent i<i)
    (h h' w w' δ : Nat → Point Rat)
    (hrec : ∀ i, 0<i → i<F → h i=cmul (w i) (h (parent i)))
    (hrec' : ∀ i, 0<i → i<F → h' i=cmul (w' i) (h' (parent i)))
    (hw : ∀ i, 0<i → i<F → w' i=cmul (w i) (add one (δ i)))
    (i : Nat) (hi : i<F) (hS : nsum ((anc parent i i).map δ) ≤ 1) :
    n1 (sub (sub (cmul (h' i) (h 0)) (cmul (h i) (h' 0)))
        (cmul (cmul (h i) (h' 0)) (csum ((anc parent i i).map δ)))) ≤
      n1 (cmul (h i) (h' 0))*(nsum ((anc parent i i).map δ)*nsum ((anc parent i i).map δ)) := by
  rw [hinge_product F parent hp h h' w w' δ hrec hrec' hw i hi]
  have e : sub (sub (cmul (cmul (h i) (h' 0)) (cprod1 ((anc parent i i).map δ))) (cmul (h i) (h' 0)))
      (cmul (cmul (h i) (h' 0)) (csum ((anc parent i i).map δ)))=
      cmul (cmul (h i) (h' 0)) (sub (sub (cprod1 ((anc parent i i).map δ)) one)
        (csum ((anc parent i i).map δ))) := by
    unfold cmul hinge sub one; apply Prod.ext <;> simp only [] <;> grind
  rw [e]
  have h1 := n1_cmul_le (cmul (h i) (h' 0)) (sub (sub (cprod1 ((anc parent i i).map δ)) one)
        (csum ((anc parent i i).map δ)))
  have h2 := prod_expansion ((anc parent i i).map δ) hS
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (n1_nonneg (cmul (h i) (h' 0)))
  exact Rat.le_trans h1 h3

theorem nsum_map_le (f : Nat → Point Rat) (B : Rat) (hB : ∀ j, n1 (f j) ≤ B) :
    ∀ l : List Nat, nsum (l.map f) ≤ l.length*B
  | [] => by show (0:Rat) ≤ (0:Nat)*B; simp
  | j :: l => by
    rw [List.map_cons]
    show n1 (f j)+nsum (l.map f) ≤ ((l.length+1 : Nat) : Rat)*B
    have := nsum_map_le f B hB l
    have := hB j
    rw [Rat.natCast_add, Rat.add_mul]
    grind

theorem csum_map_split (t : Rat) (ζ ρ : Nat → Point Rat) :
    ∀ l : List Nat, csum (l.map (fun j => add (smul t (ζ j)) (ρ j)))=
      add (smul t (csum (l.map ζ))) (csum (l.map ρ))
  | [] => by
    show ((0:Rat),(0:Rat))=add (smul t (0,0)) (0,0)
    unfold add smul; apply Prod.ext <;> simp only [] <;> grind
  | j :: l => by
    rw [List.map_cons, List.map_cons, List.map_cons, csum_cons, csum_cons, csum_cons,
      csum_map_split t ζ ρ l]
    unfold add smul; apply Prod.ext <;> simp only [] <;> grind

/-- **Taylor form of `hinge_expansion`.** If every factor perturbation is `δ j = t ζ j + ρ j`
with `n1 (ζ j) ≤ Z` and `n1 (ρ j) ≤ B`, and the face has at most `D` ancestors with
`D (t Z + B) ≤ 1`, then (division-free, root-normalised)
`h' i · h 0 = h i · h' 0 · (1 + t Σ ζ j) + O(n1 (h i · h' 0) · ((D (t Z + B))² + D B))`. -/
theorem hinge_taylor (F : Nat) (parent : Nat → Nat) (hp : ∀ i, 0<i → parent i<i)
    (h h' w w' ζ ρ : Nat → Point Rat) (t Z B : Rat) (D : Nat) (ht : 0 ≤ t)
    (hrec : ∀ i, 0<i → i<F → h i=cmul (w i) (h (parent i)))
    (hrec' : ∀ i, 0<i → i<F → h' i=cmul (w' i) (h' (parent i)))
    (hw : ∀ i, 0<i → i<F → w' i=cmul (w i) (add one (add (smul t (ζ i)) (ρ i))))
    (hζ : ∀ j, n1 (ζ j) ≤ Z) (hρ : ∀ j, n1 (ρ j) ≤ B)
    (i : Nat) (hi : i<F) (hD : (anc parent i i).length ≤ D) (hsmall : (D : Rat)*(t*Z+B) ≤ 1) :
    n1 (sub (sub (cmul (h' i) (h 0)) (cmul (h i) (h' 0)))
        (smul t (cmul (cmul (h i) (h' 0)) (csum ((anc parent i i).map ζ))))) ≤
      n1 (cmul (h i) (h' 0))*(((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B))+(D : Rat)*B) := by
  let δ : Nat → Point Rat := fun j => add (smul t (ζ j)) (ρ j)
  let l := anc parent i i
  have hZ0 : 0 ≤ Z := Rat.le_trans (n1_nonneg (ζ 0)) (hζ 0)
  have hB0 : 0 ≤ B := Rat.le_trans (n1_nonneg (ρ 0)) (hρ 0)
  have hδb : ∀ j, n1 (δ j) ≤ t*Z+B := by
    intro j
    have h1 := n1_add_le (smul t (ζ j)) (ρ j)
    have h2 := n1_smul_le t (ζ j)
    rw [Rat.abs_of_nonneg ht] at h2
    have h3 := Rat.mul_le_mul_of_nonneg_left (hζ j) ht
    have h4 := hρ j
    show n1 (add (smul t (ζ j)) (ρ j)) ≤ t*Z+B
    grind
  have hlenD : (l.length : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr hD
  have htZB : 0 ≤ t*Z+B := by have := Rat.mul_nonneg ht hZ0; grind
  have hS : nsum (l.map δ) ≤ (D : Rat)*(t*Z+B) := by
    have := nsum_map_le δ (t*Z+B) hδb l
    have := Rat.mul_le_mul_of_nonneg_right hlenD htZB
    grind
  have hS0 := nsum_nonneg (l.map δ)
  have hexp := hinge_expansion F parent hp h h' w w' δ hrec hrec' hw i hi (Rat.le_trans hS hsmall)
  have hsplit := csum_map_split t ζ ρ l
  -- the target error = expansion error + h h'0 Σρ
  have e : sub (sub (cmul (h' i) (h 0)) (cmul (h i) (h' 0)))
        (smul t (cmul (cmul (h i) (h' 0)) (csum (l.map ζ))))=
      add (sub (sub (cmul (h' i) (h 0)) (cmul (h i) (h' 0))) (cmul (cmul (h i) (h' 0)) (csum (l.map δ))))
        (cmul (cmul (h i) (h' 0)) (csum (l.map ρ))) := by
    rw [hsplit]
    unfold sub add smul cmul hinge; apply Prod.ext <;> simp only [] <;> grind
  show n1 (sub (sub (cmul (h' i) (h 0)) (cmul (h i) (h' 0)))
        (smul t (cmul (cmul (h i) (h' 0)) (csum (l.map ζ))))) ≤ _
  rw [e]
  have k1 := n1_add_le (sub (sub (cmul (h' i) (h 0)) (cmul (h i) (h' 0))) (cmul (cmul (h i) (h' 0)) (csum (l.map δ))))
        (cmul (cmul (h i) (h' 0)) (csum (l.map ρ)))
  have k2 := n1_cmul_le (cmul (h i) (h' 0)) (csum (l.map ρ))
  have k3 : n1 (csum (l.map ρ)) ≤ (D : Rat)*B := by
    have := n1_csum_le (l.map ρ)
    have := nsum_map_le ρ B hρ l
    have := Rat.mul_le_mul_of_nonneg_right hlenD hB0
    grind
  have hn := n1_nonneg (cmul (h i) (h' 0))
  have k4 := Rat.mul_le_mul_of_nonneg_left k3 hn
  have hSS : nsum (l.map δ)*nsum (l.map δ) ≤ ((D : Rat)*(t*Z+B))*((D : Rat)*(t*Z+B)) := by
    have := Rat.mul_le_mul_of_nonneg_left hS hS0
    have := Rat.mul_le_mul_of_nonneg_right hS (Rat.le_trans hS0 hS)
    grind
  have k5 := Rat.mul_le_mul_of_nonneg_left hSS hn
  have hexp' : n1 (sub (sub (cmul (h' i) (h 0)) (cmul (h i) (h' 0))) (cmul (cmul (h i) (h' 0)) (csum (l.map δ)))) ≤
      n1 (cmul (h i) (h' 0))*(nsum (l.map δ)*nsum (l.map δ)) := hexp
  rw [Rat.mul_add]
  grind

/-- Corner offset sum along the ancestors. -/
def posSum (parent : Nat → Nat) (left : Nat → Fin 3) (z : Nat → Point Rat) (q : Nat → Triangle Rat) :
    List Nat → Point Rat
  | [] => (0,0)
  | j :: js => add (cmul (cornerZ (z (parent j)) (left j)) (hingeVec q (parent j))) (posSum parent left z q js)

/-- **Every first corner is the root corner plus a sum of developed edge pieces.** -/
theorem corner_position (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (hp : ∀ i, 0<i → parent i<i)
    (q : Nat → Triangle Rat) (z : Nat → Point Rat) (htree : TreeGlued F parent left right q)
    (hz : ∀ i, i<F → HasRatio (q i) (z i)) :
    ∀ i, i<F → (q i).a=add (q 0).a (posSum parent left z q (anc parent i i)) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases h0 : i=0
    · subst h0
      rw [anc_zero]
      unfold posSum add; apply Prod.ext <;> simp only [] <;> grind
    · have hi0 : 0<i := by omega
      have hpi := hp i hi0
      obtain ⟨_, ha, _⟩ := htree i hi0 hi
      rw [anc_succ parent hp i hi0]
      show (q i).a=add (q 0).a (add (cmul (cornerZ (z (parent i)) (left i)) (hingeVec q (parent i)))
        (posSum parent left z q (anc parent (parent i) (parent i))))
      have e : sub (q (parent i)).b (q (parent i)).a=hingeVec q (parent i) := rfl
      rw [ha, corner_ratio _ _ (hz (parent i) (by omega)) (left i), e, ih (parent i) hpi (by omega)]
      unfold add; apply Prod.ext <;> simp only [] <;> grind

end ConvexUnfolding.SectionI.PropW
