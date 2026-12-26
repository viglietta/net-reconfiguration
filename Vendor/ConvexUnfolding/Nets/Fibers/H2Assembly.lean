module

public import ConvexUnfolding.Nets.Fibers.CutHolonomy
public import ConvexUnfolding.Nets.Fibers.Lemma43Rev
public import ConvexUnfolding.Nets.Body.Interface

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Assembling FHT Theorem H2 from its parts, and `H2aSpec`/`H2bSpec` from root rejections

This module composes the proved pieces of the H2 chain:
`CutHolonomy` (FHT Lemma H2.1, `D1val = −q(p)`), `H2Witness` (FHT Theorem H2 midpoint witness with
Theorem T as parameter `CorT`, and TT's proved overlap link), `H2Scores.h2_step` (the shift from
`q(x)` to `q(p)`), and `L43` (descendant sets).

Proved:
* `qS_shift`: `q(p_x + λe) = q(p_x) + λ|e|² Σ_{z∈S} κ_z` (exact);
* `hinge_of_desc`: if the list `S` is exactly `Desc K x y` and the fields of the two faces agree at
  both ends of every non-cut edge (the field is glued along hinges), then the hinge hypothesis of
  `Hol.cut_holonomy` holds;
* `root_reject`: **FHT Theorem H2 for one cut edge, all parts composed.** Under `CorT`, a
  `MaskUnfolding`, the disk/star hypotheses of `Hol.h21_cut`, the layout and field corner bindings
  of the two cut faces, positive orientation, the side reserves and the score bound
  `q(p_x) ≤ −μ` with `|e|² < 32`, `Σκ ≤ 24F`, `λ·1536F ≤ μ`, `2Γ < μ`:
  `MaskAdapter.check m mask = false`;
* `h2a_of_rejections`, `h2b_of_rejections`: the interface's `H2aSpec` / `H2bSpec` follow from
  root-rejection statements (an owner word with root-0 load `≥ T+1`, root-1 load `≥ 2T+1`, or an
  owner `2`, resp. a bad block, forces `check = false`). These are the exact shapes that
  `root_reject` produces once its parameters are supplied per root.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.Asm

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools

/-- `q(p_x + λe) = q(p_x) + λ|e|² Σκ`, `e = p_y − p_x`. -/
theorem qS_shift (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)
    (nb : Nat → List Nat) (S : List Nat) (x y : Nat) (lam : Rat) :
    qS pos u lf nb S (sub (pos y) (pos x)) (ept (pos x) (pos y) lam) =
      qS pos u lf nb S (sub (pos y) (pos x)) (pos x) +
        lam * sq (sub (pos y) (pos x)) * lsum S (fun z => kap pos u lf z (nb z)) := by
  unfold qS
  rw [Rat.mul_comm (lam * sq (sub (pos y) (pos x))), ← lsum_mul, ← lsum_add]
  apply lsum_congr; intro z _
  simp only [dot, sq, sub, ept]; grind

/-- Hinges from the descendant set: if `S` lists `Desc K x y` and fields agree across non-cut
edges, every edge from `S` to the outside other than `xy` is a hinge. -/
theorem hinge_of_desc (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat) (K : Nat → Nat → Prop)
    (S : List Nat) (nb : Nat → List Nat) (x y : Nat)
    (hS : ∀ w, w ∈ S ↔ L43.Desc K x y w)
    (hglue : ∀ z w, ¬ K z w → u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w) :
    ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = x ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w := by
  intro z hz w _ hw hzw
  apply hglue
  intro hK
  by_cases hyx : z = y ∧ w = x
  · -- `w = x ∈ S`
    exact hw (hyx.2 ▸ (hS x).mpr Reach.refl)
  · exact hw ((hS w).mpr (Reach.step ((hS z).mp hz) ⟨hK, by
      rintro (h | h)
      · exact hzw h
      · exact hyx h⟩))

theorem sqr_nonneg (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-- **FHT Theorem H2 for one cut edge, composed.** -/
theorem root_reject (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (hu : MaskUnfolding m mask X) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ μ Fb : Rat) (hT : H2W.CorT X Lay V Adm C Γ)
    (hμ : 0 < μ) (hF : 1 ≤ Fb) (hΓ : 2 * Γ < μ)
    -- the upper disk, its stars and the cut edge `x → y` (Lemma H2.1)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)
    (S : List Nat) (hS : S.Nodup) (nb : Nat → List Nat)
    (hnb : ∀ z ∈ S, (nb z).Nodup) (hcyc : ∀ z ∈ S, Cyclic lf z (nb z))
    (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (x y : Nat) (hx : x ∈ S) (hy : y ∉ S) (hxy : y ∈ nb x)
    (hhinge : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = x ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w)
    (hsq : sq (sub (pos y) (pos x)) ≠ 0) (hE : sq (sub (pos y) (pos x)) < 32)
    -- the two cut faces in the mesh, the layout and the field
    (hL : lf x y < m.faces.length) (hR : lf y x < m.faces.length) (hLR : lf x y ≠ lf y x)
    (hLa : (Lay (lf x y)).a = pos x) (hLb : (Lay (lf x y)).b = pos y)
    (hRa : (Lay (lf y x)).a = pos y) (hRb : (Lay (lf y x)).b = pos x)
    (hV0 : V (lf x y) 0 = u (lf x y) x) (hV1 : V (lf x y) 1 = u (lf x y) y)
    (hW0 : V (lf y x) 0 = u (lf y x) y) (hW1 : V (lf y x) 1 = u (lf y x) x)
    (lam : Rat) (hl0 : 0 < lam) (hl1 : lam < 1) (hlμ : lam * (1536 * Fb) ≤ μ)
    (hA0 : Adm H2W.e0) (hA1 : Adm H2W.e1) (hA2 : Adm H2W.e2) (hAL : Adm (1 - lam, lam, 0))
    (hAR : Adm (lam, 1 - lam, 0))
    (hccwL : 0 < orient (X (lf x y)).a (X (lf x y)).b (X (lf x y)).c)
    (hccwR : 0 < orient (X (lf y x)).a (X (lf y x)).b (X (lf y x)).c)
    (hsL1 : C < Dval Lay (lf x y) (lf y x) H2W.e1 H2W.e2 (lam, 1 - lam, 0))
    (hsL2 : C < Dval Lay (lf x y) (lf y x) H2W.e2 H2W.e0 (lam, 1 - lam, 0))
    (hsR1 : C < Dval Lay (lf y x) (lf x y) H2W.e1 H2W.e2 (1 - lam, lam, 0))
    (hsR2 : C < Dval Lay (lf y x) (lf x y) H2W.e2 H2W.e0 (1 - lam, lam, 0))
    -- the score at the root and the curvature bound of FHT Theorem H2
    (hqx : qS pos u lf nb S (sub (pos y) (pos x)) (pos x) ≤ -μ)
    (hK : lsum S (fun z => kap pos u lf z (nb z)) ≤ 24 * Fb) :
    MaskAdapter.check m mask = false := by
  have hE0 : 0 ≤ sq (sub (pos y) (pos x)) := by
    simp only [sq, dot]
    have h1 := sqr_nonneg (sub (pos y) (pos x)).1
    have h2 := sqr_nonneg (sub (pos y) (pos x)).2
    grind
  have hqp := Scores.h2_step μ Fb (sq (sub (pos y) (pos x))) (lsum S (fun z => kap pos u lf z (nb z))) lam
    _ _ hμ hF hE0 hE hK (Rat.le_of_lt hl0) hlμ hqx (qS_shift pos u lf nb S x y lam)
  have h21 := h21_cut pos u lf S hS nb hnb hcyc hsym x y hx hy hxy hhinge hint hsq lam
  have hD1 : μ / 2 ≤ det (sub (pos y) (pos x))
      (sub (ept (u (lf y x) x) (u (lf y x) y) lam) (ept (u (lf x y) x) (u (lf x y) y) lam)) := by
    rw [h21]; grind
  have hcutL := H2W.cut_row μ Γ (D1val Lay V (lf x y) (lf y x) H2W.e0 H2W.e1 (lam, 1 - lam, 0))
    (by rw [d1_cut_L pos u Lay V (lf x y) (lf y x) x y hLa hLb hRa hRb hV0 hV1 hW0 hW1 lam]; exact hD1) hΓ
  have hcutR := H2W.cut_row μ Γ (D1val Lay V (lf y x) (lf x y) H2W.e0 H2W.e1 (1 - lam, lam, 0))
    (by rw [d1_cut_R pos u Lay V (lf x y) (lf y x) x y hLa hLb hRa hRb hV0 hV1 hW0 hW1 lam]; exact hD1) hΓ
  exact H2W.cut_check_false m mask X Lay hu V Adm C Γ hT (lf x y) (lf y x) hL hR hLR lam hl0 hl1
    hA0 hA1 hA2 hAL hAR ⟨by rw [hRa, hLb], by rw [hRb, hLa]⟩ hccwL hccwR hcutL hcutR hsL1 hsL2 hsR1 hsR2

/-! ## `H2aSpec` and `H2bSpec` from root rejections -/

section Specs
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionG.AllMaskCount Complexity

/-- **`H2aSpec` from the three root rejections** (FHT Theorem H2 case (a) at `X_0`, `X_1`, `X_2`). -/
theorem h2a_of_rejections (mesh : W → MaskAdapter.Mesh)
    (hR0 : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      (BinarySource.compileSource src).target + 1 ≤
        SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0)) →
      MaskAdapter.check (mesh x) m = false)
    (hR1 : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      2*(BinarySource.compileSource src).target + 1 ≤
        SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1)) →
      MaskAdapter.check (mesh x) m = false)
    (hR2 : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      ∀ i, i < 3*(BinarySource.compileSource src).triples → o.getD i 0 = 2 →
      MaskAdapter.check (mesh x) m = false) :
    H2aSpec mesh := by
  intro x src hp m hm hc o ho
  refine ⟨?_, ?_, ?_⟩
  · apply Nat.le_of_not_lt; intro h
    rw [hR0 x src hp m hm o ho h] at hc; exact Bool.false_ne_true hc
  · apply Nat.le_of_not_lt; intro h
    rw [hR1 x src hp m hm o ho h] at hc; exact Bool.false_ne_true hc
  · intro i hi h
    rw [hR2 x src hp m hm o ho i hi h] at hc; exact Bool.false_ne_true hc

/-- **`H2bSpec` from the block rejection** (FHT Theorem H2 case (b), AMB Lemma 4.8). -/
theorem h2b_of_rejections (mesh : W → MaskAdapter.Mesh)
    (hRb : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length →
      ∀ ss : List Bool, ss.length = (BinarySource.compileSource src).triples →
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m)
        (CountingPadding.owners (liftBits ss)) →
      ∀ t, t < (BinarySource.compileSource src).triples →
      ((srcOf src (layoutOf x) m).drop (9*t)).take 9 = badBlock (ss.getD t false) →
      MaskAdapter.check (mesh x) m = false) :
    H2bSpec mesh := by
  intro x src hp m hm hc ss hss ho t ht h
  rw [hRb x src hp m hm ss hss ho t ht h] at hc; exact Bool.false_ne_true hc

end Specs

end ConvexUnfolding.SectionI.Fib.Asm
