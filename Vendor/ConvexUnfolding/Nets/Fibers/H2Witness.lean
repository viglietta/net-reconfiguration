module

public import ConvexUnfolding.Nets.TheoremT.Overlap
public import ConvexUnfolding.Nets.Fibers.H2Scores

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# FHT Theorem H2 (the cut-edge midpoint witness), with Theorem T as a parameter

FHT Theorem H2 (with P1 C2): at a cut edge `xy` with faces `L = (x,y,w)` and `Rt = (y,x,w')`
and the point `p = p_x + λ(p_y − p_x)` carried by both, the midpoint of the two developed copies
of `p` is interior to both developed faces, so the unfolding overlaps. Its inputs are:
Theorem T in corollary form (TT, the design notes (S3) `corT_i`, `corT_ii`), the
cut-holonomy value `D1 = −q(p) ≥ μ/2` (FHT Lemma H2.1 with `Scores.h2_step`), and the side
reserves `D0 > C` (FHT §5.2, (R-bits), (K-det)).

**Theorem T is a parameter.** `CorT X Lay V Adm C Γ` is the positive half of TT's `corT_i`
and `corT_ii` (S3) for the body development `X`, the flat layout `Lay` and the first-order field
`V` (corner-value form, TT's `D1val`), for every admissible triple of barycentric weights
(`Adm` stands for TT's side conditions: barycentric, `ℓ¹` mass and radius bounds). TT's module
`ConvexUnfolding.Nets.TheoremT.Transfer` is not yet compiled; when it is, `CorT` is to be instantiated from it.

Proved (no other hypothesis):
* `orient_mid`, `interior_mid`, `overlap_of_mid`: the midpoint of two points is interior to a
  triangle if, on each edge, the two orientations sum to a positive number;
* `cut_witness`: under `CorT`, the gluing of the cut edge in the layout, positive orientation of
  the developed faces, `0 < λ < 1`, `Γ < D1` on both cut sides and `C < D0` on the four other
  sides, the two developed faces at the cut edge have a common interior point
  (`TheoremT.OverlapWitness`);
* `cut_check_false`: with TT's proved overlap link `mask_check_false_of_overlap`, if `X` is a
  `MaskUnfolding` of the mask then `MaskAdapter.check` rejects the mask.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.H2W

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT

/-- Midpoint. -/
def mid (p q : Point Rat) : Point Rat := ((p.1+q.1)/2, (p.2+q.2)/2)

theorem orient_mid (u v p q : Point Rat) :
    orient u v (mid p q) = (orient u v p + orient u v q)/2 := by
  unfold orient mid; grind

theorem interior_mid (t : Triangle Rat) (p q : Point Rat)
    (h1 : 0 < orient t.a t.b p + orient t.a t.b q) (h2 : 0 < orient t.b t.c p + orient t.b t.c q)
    (h3 : 0 < orient t.c t.a p + orient t.c t.a q) : Interior t (mid p q) := by
  have e1 := orient_mid t.a t.b p q
  have e2 := orient_mid t.b t.c p q
  have e3 := orient_mid t.c t.a p q
  have hs : StrictEdges t (mid p q) := ⟨by rw [e1]; grind, by rw [e2]; grind, by rw [e3]; grind⟩
  have hsum := orientation_sum t (mid p q)
  have hccw : Counterclockwise t := by
    unfold Counterclockwise; obtain ⟨a, b, c⟩ := hs; grind
  exact (interior_iff_strictEdges t (mid p q) hccw).mpr hs

theorem overlap_of_mid (F : Nat) (X : Nat → Triangle Rat) (i j : Nat) (hi : i < F) (hj : j < F)
    (hij : i ≠ j) (p q : Point Rat)
    (hi1 : 0 < orient (X i).a (X i).b p + orient (X i).a (X i).b q)
    (hi2 : 0 < orient (X i).b (X i).c p + orient (X i).b (X i).c q)
    (hi3 : 0 < orient (X i).c (X i).a p + orient (X i).c (X i).a q)
    (hj1 : 0 < orient (X j).a (X j).b p + orient (X j).a (X j).b q)
    (hj2 : 0 < orient (X j).b (X j).c p + orient (X j).b (X j).c q)
    (hj3 : 0 < orient (X j).c (X j).a p + orient (X j).c (X j).a q) :
    OverlapWitness F X :=
  ⟨i, j, mid p q, hi, hj, hij, interior_mid (X i) p q hi1 hi2 hi3, interior_mid (X j) p q hj1 hj2 hj3⟩

/-- Barycentric unit weights. -/
def e0 : Rat × Rat × Rat := (1, 0, 0)
def e1 : Rat × Rat × Rat := (0, 1, 0)
def e2 : Rat × Rat × Rat := (0, 0, 1)

theorem carry_e0 (t : Triangle Rat) : carry t e0 = t.a := by
  unfold carry e0 combination; ext <;> simp <;> grind
theorem carry_e1 (t : Triangle Rat) : carry t e1 = t.b := by
  unfold carry e1 combination; ext <;> simp <;> grind
theorem carry_e2 (t : Triangle Rat) : carry t e2 = t.c := by
  unfold carry e2 combination; ext <;> simp <;> grind

/-- `Dval` is the orientation of the carried points. -/
theorem dval_orient (X : Nat → Triangle Rat) (f g : Nat) (wa wb wc : Rat × Rat × Rat) :
    Dval X f g wa wb wc = orient (carry (X f) wa) (carry (X f) wb) (carry (X g) wc) := by
  unfold Dval orient det sub; grind

/-- **Theorem T, corollary form, positive half (parameter; TT (S3) `corT_i`, `corT_ii`).** -/
def CorT (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ : Rat) : Prop :=
  (∀ f g wa wb wc, Adm wa → Adm wb → Adm wc → C < Dval Lay f g wa wb wc → 0 < Dval X f g wa wb wc) ∧
  (∀ f g wa wb wc, Adm wa → Adm wb → Adm wc → Dval Lay f g wa wb wc = 0 →
    Γ < D1val Lay V f g wa wb wc → 0 < Dval X f g wa wb wc)

/-- Orientation of an edge point: `orient a b (α a + β b + γ c) = γ · orient a b c` etc. -/
theorem orient_point_ab (t : Triangle Rat) (al be : Rat) (h : al + be = 1) :
    orient t.a t.b (carry t (al, be, 0)) = 0 := by
  unfold carry combination orient; simp only; grind
theorem orient_point_bc (t : Triangle Rat) (al be : Rat) (h : al + be = 1) :
    orient t.b t.c (carry t (al, be, 0)) = al * orient t.a t.b t.c := by
  unfold carry combination orient; simp only; grind
theorem orient_point_ca (t : Triangle Rat) (al be : Rat) (h : al + be = 1) :
    orient t.c t.a (carry t (al, be, 0)) = be * orient t.a t.b t.c := by
  unfold carry combination orient; simp only; grind

/-- **FHT Theorem H2, the cut-edge witness (Theorem T as parameter).** `L` has corners
`(x, y, w)`, `Rt` has corners `(y, x, w')` in both the layout and the development; the point `p`
has weights `wL = (1−λ, λ, 0)` in `L` and `wR = (λ, 1−λ, 0)` in `Rt`. -/
theorem cut_witness (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ : Rat) (hT : CorT X Lay V Adm C Γ)
    (L Rt : Nat) (hL : L < F) (hR : Rt < F) (hLR : L ≠ Rt) (lam : Rat) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hA0 : Adm e0) (hA1 : Adm e1) (hA2 : Adm e2) (hAL : Adm (1 - lam, lam, 0)) (hAR : Adm (lam, 1 - lam, 0))
    (hgl : (Lay Rt).a = (Lay L).b ∧ (Lay Rt).b = (Lay L).a)
    (hccwL : 0 < orient (X L).a (X L).b (X L).c) (hccwR : 0 < orient (X Rt).a (X Rt).b (X Rt).c)
    (hcutL : Γ < D1val Lay V L Rt e0 e1 (lam, 1 - lam, 0))
    (hcutR : Γ < D1val Lay V Rt L e0 e1 (1 - lam, lam, 0))
    (hsL1 : C < Dval Lay L Rt e1 e2 (lam, 1 - lam, 0)) (hsL2 : C < Dval Lay L Rt e2 e0 (lam, 1 - lam, 0))
    (hsR1 : C < Dval Lay Rt L e1 e2 (1 - lam, lam, 0)) (hsR2 : C < Dval Lay Rt L e2 e0 (1 - lam, lam, 0)) :
    OverlapWitness F X := by
  obtain ⟨hTi, hTii⟩ := hT
  -- the layout cut-side determinants vanish: both copies of `p` are the same layout point on `xy`
  have hpt : carry (Lay Rt) (lam, 1 - lam, 0) = carry (Lay L) (1 - lam, lam, 0) := by
    unfold carry combination; rw [hgl.1, hgl.2]; ext <;> simp only <;> grind
  have hD0L : Dval Lay L Rt e0 e1 (lam, 1 - lam, 0) = 0 := by
    rw [dval_orient, carry_e0, carry_e1, hpt]
    exact orient_point_ab (Lay L) (1 - lam) lam (by grind)
  have hpt' : carry (Lay L) (1 - lam, lam, 0) = carry (Lay Rt) (lam, 1 - lam, 0) := hpt.symm
  have hD0R : Dval Lay Rt L e0 e1 (1 - lam, lam, 0) = 0 := by
    rw [dval_orient, carry_e0, carry_e1, hpt']
    exact orient_point_ab (Lay Rt) lam (1 - lam) (by grind)
  -- Theorem T on the six determinants
  have c1 := hTii L Rt e0 e1 (lam, 1 - lam, 0) hA0 hA1 hAR hD0L hcutL
  have c2 := hTi L Rt e1 e2 (lam, 1 - lam, 0) hA1 hA2 hAR hsL1
  have c3 := hTi L Rt e2 e0 (lam, 1 - lam, 0) hA2 hA0 hAR hsL2
  have c4 := hTii Rt L e0 e1 (1 - lam, lam, 0) hA0 hA1 hAL hD0R hcutR
  have c5 := hTi Rt L e1 e2 (1 - lam, lam, 0) hA1 hA2 hAL hsR1
  have c6 := hTi Rt L e2 e0 (1 - lam, lam, 0) hA2 hA0 hAL hsR2
  rw [dval_orient, carry_e0, carry_e1] at c1 c4
  rw [dval_orient, carry_e1, carry_e2] at c2 c5
  rw [dval_orient, carry_e2, carry_e0] at c3 c6
  -- the developed copies of `p` and their own-face orientations
  have o1 := orient_point_ab (X L) (1 - lam) lam (by grind)
  have o2 := orient_point_bc (X L) (1 - lam) lam (by grind)
  have o3 := orient_point_ca (X L) (1 - lam) lam (by grind)
  have o4 := orient_point_ab (X Rt) lam (1 - lam) (by grind)
  have o5 := orient_point_bc (X Rt) lam (1 - lam) (by grind)
  have o6 := orient_point_ca (X Rt) lam (1 - lam) (by grind)
  have p2 : 0 < (1 - lam) * orient (X L).a (X L).b (X L).c := Rat.mul_pos (by grind) hccwL
  have p3 : 0 < lam * orient (X L).a (X L).b (X L).c := Rat.mul_pos hl0 hccwL
  have p5 : 0 < lam * orient (X Rt).a (X Rt).b (X Rt).c := Rat.mul_pos hl0 hccwR
  have p6 : 0 < (1 - lam) * orient (X Rt).a (X Rt).b (X Rt).c := Rat.mul_pos (by grind) hccwR
  refine overlap_of_mid F X L Rt hL hR hLR (carry (X L) (1 - lam, lam, 0)) (carry (X Rt) (lam, 1 - lam, 0))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [o1]; grind
  · rw [o2]; grind
  · rw [o3]; grind
  · rw [o4]; grind
  · rw [o5]; grind
  · rw [o6]; grind

/-- With TT's proved overlap link: a mask whose unfolding has such a cut edge is rejected. -/
theorem cut_check_false (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (hu : MaskUnfolding m mask X) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ : Rat) (hT : CorT X Lay V Adm C Γ)
    (L Rt : Nat) (hL : L < m.faces.length) (hR : Rt < m.faces.length) (hLR : L ≠ Rt) (lam : Rat)
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (hA0 : Adm e0) (hA1 : Adm e1) (hA2 : Adm e2) (hAL : Adm (1 - lam, lam, 0)) (hAR : Adm (lam, 1 - lam, 0))
    (hgl : (Lay Rt).a = (Lay L).b ∧ (Lay Rt).b = (Lay L).a)
    (hccwL : 0 < orient (X L).a (X L).b (X L).c) (hccwR : 0 < orient (X Rt).a (X Rt).b (X Rt).c)
    (hcutL : Γ < D1val Lay V L Rt e0 e1 (lam, 1 - lam, 0))
    (hcutR : Γ < D1val Lay V Rt L e0 e1 (1 - lam, lam, 0))
    (hsL1 : C < Dval Lay L Rt e1 e2 (lam, 1 - lam, 0)) (hsL2 : C < Dval Lay L Rt e2 e0 (lam, 1 - lam, 0))
    (hsR1 : C < Dval Lay Rt L e1 e2 (1 - lam, lam, 0)) (hsR2 : C < Dval Lay Rt L e2 e0 (1 - lam, lam, 0)) :
    MaskAdapter.check m mask = false :=
  mask_check_false_of_overlap m mask X hu
    (cut_witness m.faces.length X Lay V Adm C Γ hT L Rt hL hR hLR lam hl0 hl1 hA0 hA1 hA2 hAL hAR hgl
      hccwL hccwR hcutL hcutR hsL1 hsL2 hsR1 hsR2)

/-- The cut-side row threshold of H2: if `D1 ≥ μ/2` (Lemma H2.1 with `Scores.h2_step`) and
`2Γ < μ` (`HSchedule.gamma_lines`), then `Γ < D1`. -/
theorem cut_row (μ Γ D1 : Rat) (h1 : μ/2 ≤ D1) (h2 : 2*Γ < μ) : Γ < D1 := by grind

end ConvexUnfolding.SectionI.Fib.H2W
