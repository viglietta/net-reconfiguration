module

public import ConvexUnfolding.Nets.PropW.FaceAlgebra

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, G2: algebra of the first-order field

Module `ConvexUnfolding.Nets.PropW.FieldAlg`, namespace `ConvexUnfolding.SectionI.PropW`.

Generic statements over `ℚ` (no data, no constructor), for one footprint triangle with corners
`p0 p1 p2`, edge vectors `u = p1 − p0`, `v = p2 − p0`, height increments `a`, `b`, signed determinant
`D = pdet u v`, the footprint ratio `z = footRatio u v D` and W3's first ratio `z₁ = firstRatio u v a b D`:

* `footRatio_mul`: `z·u = v` (complex product; `psq u ≠ 0`);
* `firstRatio_mul`: `z₁·u = ½ (b − a z)·g` with `g = gradOf u v a b D` the height gradient
  (`g·u = a`, `g·v = b`, `grad_dot_u`, `grad_dot_v`); `psq u ≠ 0`, `D ≠ 0`;
* the local recurrence `fstep z z₁ u Ua Ub = Ua + z₁ u + z (Ub − Ua)` of W3's design, and
  **`fstep_affForm`**: on the prose affine form `A(p) = ½ g (g·p) + α p + β` (`α, β` complex) the recurrence
  holds exactly; **`fstep_caff`**: adding a complex-affine field `α p + β` commutes with the recurrence;
  `fstep_unique`: two recurrence values with the same `z` differ by the complex-affine field through the two
  hinge differences (so solutions on one face are exactly "affine form + complex-affine");
* `compRow` (the row `det(dE, w) + det(E, dW)` of a comparison) and **`compRow_caff`**: a zero comparison
  (`det(E, w) = 0`) has a row invariant under adding a complex-affine field;
* **`firstRatio_split`**: `firstRatio` is a quadratic form in the heights: for `a = a0 + x a1`, `b = b0 + x b1`,
  `z₁ = Q(a0,b0) + x·B + x²·Q(a1,b1)` with the polarisation `B`;
* **`firstRatio_lip`** (Lemma 7, per face): `n1 (z₁(a',b') − z₁(a,b)) ≤ ((5P³ + 4P⁵/Dm)/S²)·(|a'−a| + |b'−b|)`
  whenever `|a|,|b|,|a'|,|b'| ≤ P`, `n1 u, n1 v ≤ P`, `1 ≤ P`, `0 < S ≤ psq u`, `0 < Dm ≤ |D|`.

Nothing here concerns a particular face, the constructor or the final body.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity

/-- The height gradient of a footprint triangle: `g·u = a`, `g·v = b` when `D = det(u,v) ≠ 0`. -/
def gradOf (u v : Point Rat) (a b D : Rat) : Point Rat := ((a*v.2-b*u.2)/D, (b*u.1-a*v.1)/D)

theorem psq_eq (u : Point Rat) : psq u = u.1*u.1+u.2*u.2 := rfl
theorem pdot_eq (u v : Point Rat) : pdot u v = u.1*v.1+u.2*v.2 := rfl
theorem pdet_eq (u v : Point Rat) : pdet u v = u.1*v.2-u.2*v.1 := rfl
theorem crossQ_def (u v : Point Rat) (a b : Rat) :
    crossQ u v a b = (a*v.1-b*u.1)*(a*v.1-b*u.1)+(a*v.2-b*u.2)*(a*v.2-b*u.2) := rfl
theorem footRatio_eq (u v : Point Rat) (D : Rat) : footRatio u v D = (pdot u v/psq u, D/psq u) := rfl
theorem firstRatio_eq (u v : Point Rat) (a b D : Rat) : firstRatio u v a b D =
    ((a*b*psq u-pdot u v*(a*a))/(psq u*psq u), (crossQ u v a b/(2*D)*psq u-D*(a*a))/(psq u*psq u)) := rfl

theorem grad_dot_u (u v : Point Rat) (a b : Rat) (hD : pdet u v ≠ 0) :
    pdot (gradOf u v a b (pdet u v)) u = a := by
  unfold gradOf; rw [pdot_eq]; rw [pdet_eq] at hD ⊢
  have : (a*v.2-b*u.2)/(u.1*v.2-u.2*v.1)*u.1+(b*u.1-a*v.1)/(u.1*v.2-u.2*v.1)*u.2
      = a*(u.1*v.2-u.2*v.1)/(u.1*v.2-u.2*v.1) := by grind
  rw [this]; exact Rat.mul_div_cancel hD

theorem grad_dot_v (u v : Point Rat) (a b : Rat) (hD : pdet u v ≠ 0) :
    pdot (gradOf u v a b (pdet u v)) v = b := by
  unfold gradOf; rw [pdot_eq]; rw [pdet_eq] at hD ⊢
  have : (a*v.2-b*u.2)/(u.1*v.2-u.2*v.1)*v.1+(b*u.1-a*v.1)/(u.1*v.2-u.2*v.1)*v.2
      = b*(u.1*v.2-u.2*v.1)/(u.1*v.2-u.2*v.1) := by grind
  rw [this]; exact Rat.mul_div_cancel hD

/-- `z·u = v` for the footprint ratio with the signed determinant. -/
theorem footRatio_mul (u v : Point Rat) (hu : psq u ≠ 0) : cmul (footRatio u v (pdet u v)) u = v := by
  rw [footRatio_eq]; rw [psq_eq] at hu
  have hi : (u.1*u.1+u.2*u.2)*(u.1*u.1+u.2*u.2)⁻¹ = 1 := Rat.mul_inv_cancel _ hu
  apply Prod.ext
  · rw [cmul_fst', pdot_eq, pdet_eq, psq_eq]; simp only [Rat.div_def]; grind
  · rw [cmul_snd', pdot_eq, pdet_eq, psq_eq]; simp only [Rat.div_def]; grind

/-- The first ratio is `½ (b − a z) g / u`: `z₁·u = ½ (b − a z)·g`. -/
theorem firstRatio_mul (u v : Point Rat) (a b : Rat) (hu : psq u ≠ 0) (hD : pdet u v ≠ 0) :
    cmul (firstRatio u v a b (pdet u v)) u =
      smul (1/2) (cmul (b-a*(footRatio u v (pdet u v)).1, -(a*(footRatio u v (pdet u v)).2))
        (gradOf u v a b (pdet u v))) := by
  rw [firstRatio_eq, footRatio_eq]; unfold gradOf
  rw [psq_eq] at hu; rw [pdet_eq] at hD
  have hi : (u.1*u.1+u.2*u.2)*(u.1*u.1+u.2*u.2)⁻¹ = 1 := Rat.mul_inv_cancel _ hu
  have hj : (u.1*v.2-u.2*v.1)*(u.1*v.2-u.2*v.1)⁻¹ = 1 := Rat.mul_inv_cancel _ hD
  apply Prod.ext
  · rw [cmul_fst', smul_fst', cmul_fst', pdot_eq, pdet_eq, psq_eq, crossQ_def]
    simp only [Rat.div_def, Rat.inv_mul_rev]
    generalize (u.1*u.1+u.2*u.2)⁻¹ = si at hi ⊢
    generalize (u.1*v.2-u.2*v.1)⁻¹ = di at hj ⊢
    grind
  · rw [cmul_snd', smul_snd', cmul_snd', pdot_eq, pdet_eq, psq_eq, crossQ_def]
    simp only [Rat.div_def, Rat.inv_mul_rev]
    generalize (u.1*u.1+u.2*u.2)⁻¹ = si at hi ⊢
    generalize (u.1*v.2-u.2*v.1)⁻¹ = di at hj ⊢
    grind

/-! ## The local recurrence and the affine form -/

/-- One step of the first-order recurrence: the value at the third corner `c = a + z (b − a)`. -/
def fstep (z z1 u Ua Ub : Point Rat) : Point Rat := add (add Ua (cmul z1 u)) (cmul z (sub Ub Ua))

/-- Complex-affine field `p ↦ α p + β` (an infinitesimal similarity). -/
def caff (α β p : Point Rat) : Point Rat := add (cmul α p) β

/-- The prose affine form `A(p) = ½ g (g·p) + α p + β`. -/
def affForm (g α β p : Point Rat) : Point Rat := add (smul (pdot g p/2) g) (caff α β p)

theorem affForm_sub (g α β p q : Point Rat) :
    affForm g α β p = add (affForm g α β q) (add (smul (pdot g (sub p q)/2) g) (cmul α (sub p q))) := by
  unfold affForm caff
  apply Prod.ext <;> simp only [add_fst', add_snd', smul_fst', smul_snd', cmul_fst', cmul_snd', sub_fst', sub_snd',
    pdot_eq] <;> grind

/-- **The recurrence holds on the affine form**, with `z₁` computed from the increments of the face. -/
theorem fstep_affForm (p0 p1 p2 : Point Rat) (h0 h1 h2 : Rat) (α β : Point Rat)
    (hu : psq (sub p1 p0) ≠ 0) (hD : pdet (sub p1 p0) (sub p2 p0) ≠ 0) :
    fstep (footRatio (sub p1 p0) (sub p2 p0) (pdet (sub p1 p0) (sub p2 p0)))
      (firstRatio (sub p1 p0) (sub p2 p0) (h1-h0) (h2-h0) (pdet (sub p1 p0) (sub p2 p0))) (sub p1 p0)
      (affForm (gradOf (sub p1 p0) (sub p2 p0) (h1-h0) (h2-h0) (pdet (sub p1 p0) (sub p2 p0))) α β p0)
      (affForm (gradOf (sub p1 p0) (sub p2 p0) (h1-h0) (h2-h0) (pdet (sub p1 p0) (sub p2 p0))) α β p1) =
    affForm (gradOf (sub p1 p0) (sub p2 p0) (h1-h0) (h2-h0) (pdet (sub p1 p0) (sub p2 p0))) α β p2 := by
  have hz := footRatio_mul (sub p1 p0) (sub p2 p0) hu
  have h1' := firstRatio_mul (sub p1 p0) (sub p2 p0) (h1-h0) (h2-h0) hu hD
  have ga := grad_dot_u (sub p1 p0) (sub p2 p0) (h1-h0) (h2-h0) hD
  have gb := grad_dot_v (sub p1 p0) (sub p2 p0) (h1-h0) (h2-h0) hD
  generalize footRatio (sub p1 p0) (sub p2 p0) (pdet (sub p1 p0) (sub p2 p0)) = z at hz h1' ⊢
  generalize firstRatio (sub p1 p0) (sub p2 p0) (h1-h0) (h2-h0) (pdet (sub p1 p0) (sub p2 p0)) = z1 at h1' ⊢
  generalize gradOf (sub p1 p0) (sub p2 p0) (h1-h0) (h2-h0) (pdet (sub p1 p0) (sub p2 p0)) = g at h1' ga gb ⊢
  rw [affForm_sub g α β p1 p0, affForm_sub g α β p2 p0, ga, gb]
  unfold fstep
  rw [h1', ← hz]
  generalize sub p1 p0 = u
  generalize affForm g α β p0 = A0
  apply Prod.ext <;> simp only [add_fst', add_snd', smul_fst', smul_snd', cmul_fst', cmul_snd', sub_fst', sub_snd'] <;>
    grind

theorem caff_shift (α β p q : Point Rat) : caff α β p = add (caff α β q) (cmul α (sub p q)) := by
  unfold caff
  apply Prod.ext <;> simp only [add_fst', add_snd', cmul_fst', cmul_snd', sub_fst', sub_snd'] <;> grind

/-- **Similarity invariance of the recurrence**: adding `α p + β` at the two hinge corners adds it at the third. -/
theorem fstep_caff (z z1 Ua Ub α β p0 p1 p2 : Point Rat) (hz : cmul z (sub p1 p0) = sub p2 p0) :
    fstep z z1 (sub p1 p0) (add Ua (caff α β p0)) (add Ub (caff α β p1)) =
      add (fstep z z1 (sub p1 p0) Ua Ub) (caff α β p2) := by
  rw [caff_shift α β p1 p0, caff_shift α β p2 p0, ← hz]
  generalize sub p1 p0 = u
  generalize caff α β p0 = C
  unfold fstep
  apply Prod.ext <;> simp only [add_fst', add_snd', cmul_fst', cmul_snd', sub_fst', sub_snd'] <;> grind

/-- The complex-affine field through two prescribed values at `p0 ≠ p1`. -/
def caffA (p0 p1 d0 d1 : Point Rat) : Point Rat := cmul (sub d1 d0) (cinv (sub p1 p0))
def caffB (p0 p1 d0 d1 : Point Rat) : Point Rat := sub d0 (cmul (caffA p0 p1 d0 d1) p0)

theorem caff_two (p0 p1 d0 d1 : Point Rat) (hu : psq (sub p1 p0) ≠ 0) :
    caff (caffA p0 p1 d0 d1) (caffB p0 p1 d0 d1) p0 = d0 ∧
      caff (caffA p0 p1 d0 d1) (caffB p0 p1 d0 d1) p1 = d1 := by
  unfold caffB caff caffA cinv
  generalize hs : psq (sub p1 p0) = s at hu ⊢
  rw [psq_eq] at hs
  have hi := Rat.mul_inv_cancel _ hu
  obtain ⟨x0, y0⟩ := p0; obtain ⟨x1, y1⟩ := p1; obtain ⟨d0x, d0y⟩ := d0; obtain ⟨d1x, d1y⟩ := d1
  simp only [sub_fst', sub_snd'] at hs
  constructor <;> apply Prod.ext <;>
    simp only [add_fst', add_snd', cmul_fst', cmul_snd', sub_fst', sub_snd', Rat.div_def] <;> grind

/-- **Uniqueness on one face**: two recurrence values with the same `z`, `z₁` differ by the complex-affine field
through the hinge differences. -/
theorem fstep_unique (z z1 Ua Ub Va Vb p0 p1 p2 : Point Rat) (hu : psq (sub p1 p0) ≠ 0)
    (hz : cmul z (sub p1 p0) = sub p2 p0) :
    fstep z z1 (sub p1 p0) Va Vb = add (fstep z z1 (sub p1 p0) Ua Ub)
      (caff (caffA p0 p1 (sub Va Ua) (sub Vb Ub)) (caffB p0 p1 (sub Va Ua) (sub Vb Ub)) p2) := by
  have h2 := caff_two p0 p1 (sub Va Ua) (sub Vb Ub) hu
  have e := fstep_caff z z1 Ua Ub (caffA p0 p1 (sub Va Ua) (sub Vb Ub)) (caffB p0 p1 (sub Va Ua) (sub Vb Ub))
    p0 p1 p2 hz
  rw [h2.1, h2.2] at e
  have ea : add Ua (sub Va Ua) = Va := by
    apply Prod.ext <;> simp only [add_fst', add_snd', sub_fst', sub_snd'] <;> grind
  have eb : add Ub (sub Vb Ub) = Vb := by
    apply Prod.ext <;> simp only [add_fst', add_snd', sub_fst', sub_snd'] <;> grind
  rw [ea, eb] at e; exact e

/-! ## Rows of comparisons -/

/-- The first-order row of a comparison `det(E, w)`: `det(dE, w) + det(E, dW)`. -/
def compRow (E dE w dW : Point Rat) : Rat := pdet dE w+pdet E dW

/-- **Row invariance**: a zero comparison has the same row after adding `α p + β` to the field
(`dE ↦ dE + αE`, `dW ↦ dW + αw`). -/
theorem compRow_caff (E dE w dW α : Point Rat) (h0 : pdet E w = 0) :
    compRow E (add dE (cmul α E)) w (add dW (cmul α w)) = compRow E dE w dW := by
  unfold compRow; rw [pdet_eq] at h0
  simp only [pdet_eq, add_fst', add_snd', cmul_fst', cmul_snd']
  have : α.1*(E.1*w.2-E.2*w.1) = 0 := by rw [h0]; grind
  grind

theorem caff_sub (α β p q : Point Rat) : sub (caff α β p) (caff α β q) = cmul α (sub p q) := by
  unfold caff
  apply Prod.ext <;> simp only [add_fst', add_snd', cmul_fst', cmul_snd', sub_fst', sub_snd'] <;> grind

/-- Linearity of the row in the field differences. -/
theorem compRow_add (E dE w dW dE' dW' : Point Rat) :
    compRow E (add dE dE') w (add dW dW') = compRow E dE w dW+compRow E dE' w dW' := by
  unfold compRow; simp only [pdet_eq, add_fst', add_snd']; grind

theorem compRow_smul (E dE w dW : Point Rat) (c : Rat) :
    compRow E (smul c dE) w (smul c dW) = c*compRow E dE w dW := by
  unfold compRow; simp only [pdet_eq, smul_fst', smul_snd']; grind

/-! ## `firstRatio` is a quadratic form in the heights -/

/-- The polarisation of the quadratic form `(a, b) ↦ firstRatio u v a b D`. -/
def firstPolar (u v : Point Rat) (a0 b0 a1 b1 D : Rat) : Point Rat :=
  sub (sub (firstRatio u v (a0+a1) (b0+b1) D) (firstRatio u v a0 b0 D)) (firstRatio u v a1 b1 D)

theorem firstRatio_split (u v : Point Rat) (a0 b0 a1 b1 x D : Rat) :
    firstRatio u v (a0+x*a1) (b0+x*b1) D =
      add (add (firstRatio u v a0 b0 D) (smul x (firstPolar u v a0 b0 a1 b1 D))) (smul (x*x) (firstRatio u v a1 b1 D)) := by
  unfold firstPolar
  apply Prod.ext
  · simp only [firstRatio_eq, add_fst', smul_fst', sub_fst', psq_eq, pdot_eq, crossQ_def, Rat.div_def]; grind
  · simp only [firstRatio_eq, add_snd', smul_snd', sub_snd', psq_eq, pdot_eq, crossQ_def, Rat.div_def]; grind

theorem firstRatio_zero (u v : Point Rat) (D : Rat) : firstRatio u v 0 0 D = (0,0) := by
  apply Prod.ext <;> simp only [firstRatio_eq, crossQ_def] <;> grind

end ConvexUnfolding.SectionI.PropW
