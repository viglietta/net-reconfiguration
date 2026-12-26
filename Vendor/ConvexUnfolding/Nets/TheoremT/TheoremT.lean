module

public import ConvexUnfolding.Nets.TheoremT.Strain
public import ConvexUnfolding.Nets.TheoremT.Overlap
public import ConvexUnfolding.Nets.PropW.Separation

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T (FHT §4.3) for glued rational developments, from per-face ratio expansions

Module `ConvexUnfolding.Nets.TheoremT.TheoremT`, namespace `ConvexUnfolding.SectionI.TheoremT`.

Setting: a tree of `F` faces (`parent i < i`), its flat layout `Lay` (ratios `z`, reference corner heights
`Hgt`), and a glued rational development `Bod` of the body (e.g. the `DeterministicTreeChecker` candidate;
ratios `z'`). W's similarity `normal` (fixing the root corner and the root hinge vector) gives `X`.

Proved (over `ℚ`):

* `normal_tree`, `normal_ratio`, `normal_root_a`, `normal_root_h`, `rootFactor_spec`: `X` is glued, has the
  same ratios `z'`, and the same root corner and root hinge vector as `Lay`;
* `Dval_normal`: `D(X) = |c₀|²·D(Bod)` for carried points; `sign_normal`: the signs agree;
* `normal_injective`, `overlap_normal`: an overlap witness in `X` is one in `Bod`;
* **`theoremT_normalised`** (Theorem T, first inequality, normalised frame): under the per-face
  ratio expansion `z' = z + t η + σ` and the bounds of `Corners.corner_expansion`,
  `|D(X) − D0 − t·D1(tfield)| ≤ remT`, with the explicit rational remainder of `Transfer.transfer_T`
  at `E = cornerE`;
* **`theoremT_FHT`**: if moreover every face's `η` satisfies the first-order ratio equations
  (`Strain.RatioEqs`) for the heights `Hgt` (glued along hinges), then for **every** first-order field `U`
  of the tree in FHT's sense, `|D(X) − (1 − tκ)·D0 − t·D1(U)| ≤ remT`, `κ = kappaRoot`;
* **`corollaryT_ii`**: for `D0 = 0`, `remT ≤ Γ t` and `Γ < |D1(U)|`: `D(Bod)` has the sign of `D1(U)`;
  **`corollaryT_i`**: for `|D(X) − D0| ≤ C < |D0|` (from `transfer_T0`): `D(Bod)` has the sign of `D0`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.AffineNormalization
  ConvexUnfolding.SectionI.PropW

/-! ### W's normalisation -/

/-- The similarity fixing the root corner and mapping the root hinge of `Bod` by `c₀`. -/
def normal (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat) : Point Rat → Point Rat :=
  simil c0 (Bod 0).a (Lay 0).a

/-- The normalised development. -/
def normalDev (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat) (i : Nat) : Triangle Rat :=
  mapTriangle (normal c0 Bod Lay) (Bod i)

/-- The root factor `c₀ = h₀ / h'₀`. -/
def rootFactor (Bod Lay : Nat → Triangle Rat) : Point Rat :=
  cmul (hingeVec Lay 0) (cinv (hingeVec Bod 0))

theorem rootFactor_spec (Bod Lay : Nat → Triangle Rat) (h : sq (hingeVec Bod 0)≠0) :
    cmul (rootFactor Bod Lay) (hingeVec Bod 0)=hingeVec Lay 0 := by
  unfold rootFactor
  rw [cmul_assoc, cmul_comm (cinv _), cmul_cinv _ h, cmul_one]

theorem normal_tree (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3) (c0 : Point Rat)
    (Bod Lay : Nat → Triangle Rat) (h : TreeGlued F parent left right Bod) :
    TreeGlued F parent left right (normalDev c0 Bod Lay) :=
  tree_map F parent left right Bod (normal c0 Bod Lay) h

theorem normal_ratio (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat) (i : Nat) (zz : Point Rat)
    (h : HasRatio (Bod i) zz) : HasRatio (normalDev c0 Bod Lay i) zz := by
  unfold HasRatio at *
  unfold normalDev mapTriangle normal simil
  simp only []
  rw [h]
  simp only [add, sub, cmul, hinge]; apply Prod.ext <;> simp only [] <;> grind

theorem normal_root_a (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat) :
    (normalDev c0 Bod Lay 0).a=(Lay 0).a := by
  unfold normalDev mapTriangle normal simil
  simp only [add, sub, hinge]; apply Prod.ext <;> simp only [] <;> grind

theorem normal_root_h (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat)
    (h : cmul c0 (hingeVec Bod 0)=hingeVec Lay 0) :
    hingeVec (normalDev c0 Bod Lay) 0=hingeVec Lay 0 := by
  rw [← h]
  unfold hingeVec normalDev mapTriangle normal simil
  simp only [add, sub, cmul, hinge]; apply Prod.ext <;> simp only [] <;> grind

theorem carry_normal (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat) (i : Nat) (w : Rat × Rat × Rat)
    (hw : Bary w) : carry (normalDev c0 Bod Lay i) w=normal c0 Bod Lay (carry (Bod i) w) :=
  (simil_preserves c0 (Bod 0).a (Lay 0).a (Bod i) w.1 w.2.1 w.2.2 hw).symm

/-- `D` scales by `|c₀|²`. -/
theorem Dval_normal (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat) (f g : Nat) (wa wb wc : Rat × Rat × Rat)
    (ha : Bary wa) (hb : Bary wb) (hc : Bary wc) :
    Dval (normalDev c0 Bod Lay) f g wa wb wc=sq c0*Dval Bod f g wa wb wc := by
  unfold Dval
  rw [carry_normal c0 Bod Lay f wa ha, carry_normal c0 Bod Lay f wb hb, carry_normal c0 Bod Lay g wc hc]
  unfold normal simil
  exact D_simil c0 (Bod 0).a (Lay 0).a _ _ _

theorem sign_normal (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat) (f g : Nat) (wa wb wc : Rat × Rat × Rat)
    (ha : Bary wa) (hb : Bary wb) (hc : Bary wc) (hc0 : 0<sq c0) :
    (0<Dval (normalDev c0 Bod Lay) f g wa wb wc → 0<Dval Bod f g wa wb wc) ∧
    (Dval (normalDev c0 Bod Lay) f g wa wb wc<0 → Dval Bod f g wa wb wc<0) := by
  rw [Dval_normal c0 Bod Lay f g wa wb wc ha hb hc]
  generalize Dval Bod f g wa wb wc=d
  constructor
  · intro h
    by_cases hd : 0<d
    · exact hd
    · have : sq c0*d ≤ 0 := by
        have := Rat.mul_le_mul_of_nonneg_left (show d ≤ 0 by grind) (Rat.le_of_lt hc0); grind
      grind
  · intro h
    by_cases hd : d<0
    · exact hd
    · have : 0 ≤ sq c0*d := Rat.mul_nonneg (Rat.le_of_lt hc0) (by grind)
      grind

theorem normal_injective (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat) (hc0 : sq c0≠0) :
    ∀ x y, normal c0 Bod Lay x=normal c0 Bod Lay y → x=y := by
  intro x y h
  unfold normal simil at h
  have e : cmul c0 (sub x (Bod 0).a)=cmul c0 (sub y (Bod 0).a) := by
    unfold cmul; simp only [add] at h
    apply Prod.ext
    · have := congrArg Prod.fst h; simp only [] at this; grind
    · have := congrArg Prod.snd h; simp only [] at this; grind
  have e2 := congrArg (cmul (cinv c0)) e
  rw [← cmul_assoc, ← cmul_assoc, cmul_comm (cinv c0), cmul_cinv _ hc0, cmul_comm one, cmul_one,
    cmul_comm one, cmul_one] at e2
  unfold sub at e2
  apply Prod.ext
  · have := congrArg Prod.fst e2; simp only [] at this; grind
  · have := congrArg Prod.snd e2; simp only [] at this; grind

/-- An overlap found in the normalised frame is an overlap of the development itself. -/
theorem overlap_normal (F : Nat) (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat) (hc0 : sq c0≠0)
    (h : OverlapWitness F (normalDev c0 Bod Lay)) : OverlapWitness F Bod :=
  overlap_of_map F (normal c0 Bod Lay) (simil_preserves c0 (Bod 0).a (Lay 0).a)
    (normal_injective c0 Bod Lay hc0) Bod h

/-! ### Theorem T -/

/-- The remainder of Theorem T. -/
def remT (t E Bw A0 A1 B0 B1 : Rat) : Rat :=
  t*t*A1*B1+(A0+t*A1)*(2*Bw*E)+(2*Bw*E)*(B0+t*B1+2*Bw*E)

section Main
variable (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
  (Lay Bod : Nat → Triangle Rat) (z z' η σ : Nat → Point Rat) (c0 : Point Rat)

/-- **Theorem T, first inequality, in the normalised frame.** -/
theorem theoremT_normalised (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (htB : TreeGlued F parent left right Bod)
    (hzL : ∀ i, i<F → HasRatio (Lay i) (z i)) (hzB : ∀ i, i<F → HasRatio (Bod i) (z' i))
    (hc0 : cmul c0 (hingeVec Bod 0)=hingeVec Lay 0) (hh0 : 0<n1 (hingeVec Lay 0))
    (t Z B Hh Zc Hη Hσ : Rat) (D : Nat) (ht : 0 ≤ t)
    (hz' : ∀ i, i<F → z' i=add (add (z i) (smul t (η i))) (σ i))
    (hw : ∀ i, 0<i → i<F → sq (wf parent left right z i)≠0)
    (hZ : ∀ j, n1 (zetaF F parent left right z η j) ≤ Z) (hB : ∀ j, n1 (zetaF F parent left right z σ j) ≤ B)
    (hD : ∀ i, i<F → (anc parent i i).length ≤ D) (hsmall : (D : Rat)*(t*Z+B) ≤ 1)
    (hHh : ∀ i, i<F → n1 (hingeVec Lay i) ≤ Hh) (hZc : ∀ i, i<F → ∀ k, n1 (cornerZ (z i) k) ≤ Zc)
    (hη : ∀ i, i<F → n1 (η i) ≤ Hη) (hσ : ∀ i, i<F → n1 (σ i) ≤ Hσ)
    (f g : Nat) (hf : f<F) (hg : g<F) (wa wb wc : Rat × Rat × Rat) (Bw A0 A1 B0 B1 : Rat)
    (hma : bmass wa ≤ Bw) (hmb : bmass wb ≤ Bw) (hmc : bmass wc ≤ Bw)
    (hA0 : n1 (sub (carry (Lay f) wb) (carry (Lay f) wa)) ≤ A0)
    (hA1 : n1 (sub (carry (cornerTri (tfield F parent left right Lay z η) f) wb)
      (carry (cornerTri (tfield F parent left right Lay z η) f) wa)) ≤ A1)
    (hB0 : n1 (sub (carry (Lay g) wc) (carry (Lay f) wa)) ≤ B0)
    (hB1 : n1 (sub (carry (cornerTri (tfield F parent left right Lay z η) g) wc)
      (carry (cornerTri (tfield F parent left right Lay z η) f) wa)) ≤ B1) :
    (Dval (normalDev c0 Bod Lay) f g wa wb wc-Dval Lay f g wa wb wc-
        t*D1val Lay (tfield F parent left right Lay z η) f g wa wb wc).abs ≤
      remT t (cornerE t Z B Hh Zc Hη Hσ D) Bw A0 A1 B0 B1 := by
  have hX := corner_expansion F parent left right Lay (normalDev c0 Bod Lay) z z' η σ hp htL
    (normal_tree F parent left right c0 Bod Lay htB) hzL
    (fun i hi => normal_ratio c0 Bod Lay i (z' i) (hzB i hi))
    (normal_root_a c0 Bod Lay) (normal_root_h c0 Bod Lay hc0) hh0 t Z B Hh Zc Hη Hσ D ht hz' hw
    hZ hB hD hsmall hHh hZc hη hσ
  have hE : 0 ≤ cornerE t Z B Hh Zc Hη Hσ D :=
    Rat.le_trans (n1_nonneg _) (hX f hf 0)
  exact transfer_T (normalDev c0 Bod Lay) Lay (tfield F parent left right Lay z η) t
    (cornerE t Z B Hh Zc Hη Hσ D) Bw A0 A1 B0 B1 f g wa wb wc ht (hX f hf) (hX g hg) hma hmb hmc hE
    hA0 hA1 hB0 hB1

/-- **Theorem T with the first-order field of the tree itself (FHT §4.3 / AMB §1.6).** -/
theorem theoremT_FHT (hp : ∀ i, 0<i → parent i<i)
    (htL : TreeGlued F parent left right Lay) (htB : TreeGlued F parent left right Bod)
    (hzL : ∀ i, i<F → HasRatio (Lay i) (z i)) (hzB : ∀ i, i<F → HasRatio (Bod i) (z' i))
    (hnd : ∀ i, i<F → Nondegenerate (Lay i))
    (hc0 : cmul c0 (hingeVec Bod 0)=hingeVec Lay 0) (hh0 : 0<n1 (hingeVec Lay 0))
    (Hgt : Nat → Fin 3 → Rat)
    (hHg : ∀ i, 0<i → i<F → Hgt i 0=Hgt (parent i) (left i) ∧ Hgt i 1=Hgt (parent i) (right i))
    (hR : ∀ i, i<F → RatioEqs (z i) (η i) (hingeVec Lay i) (Hgt i 0) (Hgt i 1) (Hgt i 2))
    (U : Nat → Fin 3 → Point Rat) (hU : FirstOrderField F parent left right Lay Hgt U)
    (t Z B Hh Zc Hη Hσ : Rat) (D : Nat) (ht : 0 ≤ t)
    (hz' : ∀ i, i<F → z' i=add (add (z i) (smul t (η i))) (σ i))
    (hw : ∀ i, 0<i → i<F → sq (wf parent left right z i)≠0)
    (hZ : ∀ j, n1 (zetaF F parent left right z η j) ≤ Z) (hB : ∀ j, n1 (zetaF F parent left right z σ j) ≤ B)
    (hD : ∀ i, i<F → (anc parent i i).length ≤ D) (hsmall : (D : Rat)*(t*Z+B) ≤ 1)
    (hHh : ∀ i, i<F → n1 (hingeVec Lay i) ≤ Hh) (hZc : ∀ i, i<F → ∀ k, n1 (cornerZ (z i) k) ≤ Zc)
    (hη : ∀ i, i<F → n1 (η i) ≤ Hη) (hσ : ∀ i, i<F → n1 (σ i) ≤ Hσ)
    (f g : Nat) (hf : f<F) (hg : g<F) (wa wb wc : Rat × Rat × Rat) (ha : Bary wa) (hb : Bary wb)
    (hc : Bary wc) (Bw A0 A1 B0 B1 : Rat)
    (hma : bmass wa ≤ Bw) (hmb : bmass wb ≤ Bw) (hmc : bmass wc ≤ Bw)
    (hA0 : n1 (sub (carry (Lay f) wb) (carry (Lay f) wa)) ≤ A0)
    (hA1 : n1 (sub (carry (cornerTri (tfield F parent left right Lay z η) f) wb)
      (carry (cornerTri (tfield F parent left right Lay z η) f) wa)) ≤ A1)
    (hB0 : n1 (sub (carry (Lay g) wc) (carry (Lay f) wa)) ≤ B0)
    (hB1 : n1 (sub (carry (cornerTri (tfield F parent left right Lay z η) g) wc)
      (carry (cornerTri (tfield F parent left right Lay z η) f) wa)) ≤ B1) :
    (Dval (normalDev c0 Bod Lay) f g wa wb wc-(1-t*kappaRoot Lay Hgt)*Dval Lay f g wa wb wc-
        t*D1val Lay U f g wa wb wc).abs ≤
      remT t (cornerE t Z B Hh Zc Hη Hσ D) Bw A0 A1 B0 B1 := by
  have h := theoremT_normalised F parent left right Lay Bod z z' η σ c0 hp htL htB hzL hzB hc0 hh0
    t Z B Hh Zc Hη Hσ D ht hz' hw hZ hB hD hsmall hHh hZc hη hσ f g hf hg wa wb wc Bw A0 A1 B0 B1
    hma hmb hmc hA0 hA1 hB0 hB1
  have hh0' : sq (hingeVec Lay 0)≠0 := by
    intro hz
    have := (sq_zero_iff _).mp hz
    rw [this] at hh0
    unfold zero at hh0
    rw [n1_zero] at hh0
    exact absurd hh0 (by decide)
  have hd := D1_of_scaled F parent left right Lay Hgt (kappaRoot Lay Hgt) U (tfield F parent left right Lay z η)
    htL hnd hU (tfield_glued F parent left right Lay z η hp htL hzL hw)
    (tfield_strain F parent left right Lay z η Hgt hp htL hzL hw hHg hh0' hR) f g hf hg wa wb wc ha hb hc
  rw [hd]
  have e : Dval (normalDev c0 Bod Lay) f g wa wb wc-(1-t*kappaRoot Lay Hgt)*Dval Lay f g wa wb wc-
      t*(D1val Lay (tfield F parent left right Lay z η) f g wa wb wc+kappaRoot Lay Hgt*Dval Lay f g wa wb wc)=
      Dval (normalDev c0 Bod Lay) f g wa wb wc-Dval Lay f g wa wb wc-
        t*D1val Lay (tfield F parent left right Lay z η) f g wa wb wc := by grind
  rw [e]; exact h

end Main

/-! ### Corollary T -/

/-- **Corollary T (ii)** in the candidate frame: a zero comparison with a large first-order row. -/
theorem corollaryT_ii (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat) (f g : Nat)
    (wa wb wc : Rat × Rat × Rat) (ha : Bary wa) (hb : Bary wb) (hc : Bary wc) (hc0 : 0<sq c0)
    (t κ D1 rem Γ : Rat) (ht : 0<t) (hD0 : Dval Lay f g wa wb wc=0)
    (hT : (Dval (normalDev c0 Bod Lay) f g wa wb wc-(1-t*κ)*Dval Lay f g wa wb wc-t*D1).abs ≤ rem)
    (hrem : rem ≤ Γ*t) (hrow : Γ<D1.abs) :
    (0<D1 → 0<Dval Bod f g wa wb wc) ∧ (D1<0 → Dval Bod f g wa wb wc<0) := by
  rw [hD0] at hT
  have hs := sign_normal c0 Bod Lay f g wa wb wc ha hb hc hc0
  have hc2 := corT_ii (Dval (normalDev c0 Bod Lay) f g wa wb wc) 0 D1 t Γ ht rfl
    (by have e : Dval (normalDev c0 Bod Lay) f g wa wb wc-(1-t*κ)*0-t*D1=
          Dval (normalDev c0 Bod Lay) f g wa wb wc-0-t*D1 := by grind
        rw [e] at hT; exact Rat.le_trans hT hrem) hrow
  exact ⟨fun h => hs.1 (hc2.1 h), fun h => hs.2 (hc2.2 h)⟩

/-- **Corollary T (i)** in the candidate frame: a large reference comparison keeps its sign. -/
theorem corollaryT_i (c0 : Point Rat) (Bod Lay : Nat → Triangle Rat) (f g : Nat)
    (wa wb wc : Rat × Rat × Rat) (ha : Bary wa) (hb : Bary wb) (hc : Bary wc) (hc0 : 0<sq c0) (C : Rat)
    (hT : (Dval (normalDev c0 Bod Lay) f g wa wb wc-Dval Lay f g wa wb wc).abs ≤ C)
    (hgap : C<(Dval Lay f g wa wb wc).abs) :
    (0<Dval Lay f g wa wb wc → 0<Dval Bod f g wa wb wc) ∧
    (Dval Lay f g wa wb wc<0 → Dval Bod f g wa wb wc<0) := by
  have hs := sign_normal c0 Bod Lay f g wa wb wc ha hb hc hc0
  have h := corT_i _ _ C hT hgap
  exact ⟨fun hp => hs.1 (h.1 hp), fun hn => hs.2 (h.2 hn)⟩

end ConvexUnfolding.SectionI.TheoremT
