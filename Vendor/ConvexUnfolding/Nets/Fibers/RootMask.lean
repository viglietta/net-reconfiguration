module

public import ConvexUnfolding.Nets.Fibers.HUniq
public import ConvexUnfolding.Nets.Fibers.RefG4
public import ConvexUnfolding.Nets.Fibers.H2Assembly
public import ConvexUnfolding.Nets.TheoremT.CorTBridge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# FHT Theorem H2 at a root of a decoded mask, with Theorem T in TT's `CorTF` form

Proved:
* `root_reject_F`: `Asm.root_reject` with Theorem T as TT's `CorTF m.faces.length …` (faces of the
  tree only; the form of TT's `corT_con_body`), routed through TT's `cut_check_false_F`.
  `Asm.root_reject` is unchanged;
* `descList`, `mem_descList`, `descList_nodup`: for any relation `K` and any bound `n` on the
  descendants, the descendant set `Desc K x y` as a duplicate-free list (`Classical` decidability;
  only membership is used);
* `desc_lt`: for a decoded mask (`ExteriorDecode.decode`, three-root cut, owner word) and the H1
  consequences `hfree`, `hreach`, every descendant of `X_c` is `< 285 + N`;
* `root_reject_mask`: **FHT Theorem H2 at root `X_c` of a decoded mask.** The list `S` is the
  descendant set of `X_c` through its parent edge `X_c y` in the cut relation `Kmask N mask`; the
  hinge hypothesis of Lemma H2.1 is derived from the gluing of the field across retained labels;
  `x = X_c ∈ S` is proved; `y ∉ S` is the H1 acyclicity `¬ Desc K c y y`; the parent `y` is a G4
  candidate (Lemma 4.3, all its data discharged, `huniq` included). Conclusion: `check = false`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.RM

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Fib.L43 ConvexUnfolding.SectionI.Fib.MC

/-- **FHT Theorem H2 for one cut edge, with `CorTF`** (faces of the tree only). -/
theorem root_reject_F (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (hu : MaskUnfolding m mask X) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ μ Fb : Rat) (hT : CorTF m.faces.length X Lay V Adm C Γ)
    (hμ : 0 < μ) (hF : 1 ≤ Fb) (hΓ : 2 * Γ < μ)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)
    (S : List Nat) (hS : S.Nodup) (nb : Nat → List Nat)
    (hnb : ∀ z ∈ S, (nb z).Nodup) (hcyc : ∀ z ∈ S, Cyclic lf z (nb z))
    (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (x y : Nat) (hx : x ∈ S) (hy : y ∉ S) (hxy : y ∈ nb x)
    (hhinge : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = x ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w)
    (hsq : sq (sub (pos y) (pos x)) ≠ 0) (hE : sq (sub (pos y) (pos x)) < 32)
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
    (hqx : qS pos u lf nb S (sub (pos y) (pos x)) (pos x) ≤ -μ)
    (hK : lsum S (fun z => kap pos u lf z (nb z)) ≤ 24 * Fb) :
    MaskAdapter.check m mask = false := by
  have hE0 : 0 ≤ sq (sub (pos y) (pos x)) := by
    simp only [sq, dot]
    have h1 := Asm.sqr_nonneg (sub (pos y) (pos x)).1
    have h2 := Asm.sqr_nonneg (sub (pos y) (pos x)).2
    grind
  have hqp := Scores.h2_step μ Fb (sq (sub (pos y) (pos x))) (lsum S (fun z => kap pos u lf z (nb z))) lam
    _ _ hμ hF hE0 hE hK (Rat.le_of_lt hl0) hlμ hqx (Asm.qS_shift pos u lf nb S x y lam)
  have h21 := h21_cut pos u lf S hS nb hnb hcyc hsym x y hx hy hxy hhinge hint hsq lam
  have hD1 : μ / 2 ≤ det (sub (pos y) (pos x))
      (sub (ept (u (lf y x) x) (u (lf y x) y) lam) (ept (u (lf x y) x) (u (lf x y) y) lam)) := by
    rw [h21]; grind
  have hcutL := H2W.cut_row μ Γ (D1val Lay V (lf x y) (lf y x) H2W.e0 H2W.e1 (lam, 1 - lam, 0))
    (by rw [d1_cut_L pos u Lay V (lf x y) (lf y x) x y hLa hLb hRa hRb hV0 hV1 hW0 hW1 lam]; exact hD1) hΓ
  have hcutR := H2W.cut_row μ Γ (D1val Lay V (lf y x) (lf x y) H2W.e0 H2W.e1 (1 - lam, lam, 0))
    (by rw [d1_cut_R pos u Lay V (lf x y) (lf y x) x y hLa hLb hRa hRb hV0 hV1 hW0 hW1 lam]; exact hD1) hΓ
  exact cut_check_false_F m mask X Lay hu V Adm C Γ hT (lf x y) (lf y x) hL hR hLR lam hl0 hl1
    hA0 hA1 hA2 hAL hAR ⟨by rw [hRa, hLb], by rw [hRb, hLa]⟩ hccwL hccwR hcutL hcutR hsL1 hsL2 hsR1 hsR2

/-! ## The descendant set as a list -/

open Classical in
/-- The descendants `w < n` of `x` through its parent edge `xy`. -/
noncomputable def descList (K : Nat → Nat → Prop) (x y n : Nat) : List Nat :=
  (List.range n).filter (fun w => decide (Desc K x y w))

open Classical in
theorem mem_descList (K : Nat → Nat → Prop) (x y n : Nat) (hB : ∀ w, Desc K x y w → w < n) (w : Nat) :
    w ∈ descList K x y n ↔ Desc K x y w := by
  unfold descList
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨hB w h, h⟩⟩

theorem descList_nodup (K : Nat → Nat → Prop) (x y n : Nat) : (descList K x y n).Nodup :=
  List.nodup_range.filter _

/-- Every descendant of `X_c` in a decoded mask is a vertex `< 285 + N`. -/
theorem desc_lt (N : Nat) (m : List Bool) (o : List Nat) (c y : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (h3 : ThreeRootCut N (srcPart (3*N) (srcPos N) m)) (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o)
    (hdec : ExteriorDecode.decode N (extPart 2697 (extPos N) m) = true)
    (hpar : Kmask N m c y) (hfree : ∀ w, Desc (Kmask N m) c y w → stopB w = false)
    (hreach : ∃ r, stopB r = true ∧ Reach (Kmask N m) c r) :
    ∀ w, Desc (Kmask N m) c y w → w < 285 + N := by
  intro w hw
  have hb : baseOf c < 285 := by
    obtain ⟨_, hbv⟩ := HU.rows_of c hc
    unfold baseOf
    rcases hbv with h | h | h <;> rw [h] <;> decide
  rcases (HU.desc_mask_dec N m o c y hc h3 ho hdec hpar hfree hreach).2 w hw with h | h | h | h
  · omega
  · unfold Src at h; omega
  · omega
  · have := RG4.helper_lt c hc w h; omega

/-! ## Theorem H2 at a root of a decoded mask -/

/-- **FHT Theorem H2 at root `X_c` of a decoded mask.** `S` is any duplicate-free list with
`w ∈ S ↔ Desc (Kmask N mask) c y w` (e.g. `descList … (285+N)`, see `desc_lt`). -/
theorem root_reject_mask (N : Nat) (o : List Nat) (c y : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (m : MaskAdapter.Mesh) (mask : List Bool)
    -- combinatorics of the mask
    (h3 : ThreeRootCut N (srcPart (3*N) (srcPos N) mask))
    (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) mask) o)
    (hdec : ExteriorDecode.decode N (extPart 2697 (extPos N) mask) = true)
    -- the parent edge and the H1 consequences
    (hpar : Kmask N mask c y) (hfree : ∀ w, Desc (Kmask N mask) c y w → stopB w = false)
    (hreach : ∃ r, stopB r = true ∧ Reach (Kmask N mask) c r)
    (hacyc : ¬ Desc (Kmask N mask) c y y)
    -- Theorem T and the development
    (X Lay : Nat → Triangle Rat) (hu : MaskUnfolding m mask X) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ μ Fb : Rat) (hT : CorTF m.faces.length X Lay V Adm C Γ)
    (hμ : 0 < μ) (hF : 1 ≤ Fb) (hΓ : 2 * Γ < μ)
    -- the descendant list
    (S : List Nat) (hSn : S.Nodup) (hSd : ∀ w, w ∈ S ↔ Desc (Kmask N mask) c y w)
    -- disk data on the descendants
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat) (nb : Nat → List Nat)
    (hnb : ∀ z ∈ S, (nb z).Nodup) (hcyc : ∀ z ∈ S, Cyclic lf z (nb z))
    (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w) (hxy : y ∈ nb c)
    (hglue : ∀ z ∈ S, ∀ w ∈ nb z, ¬ Kmask N mask z w →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w)
    (hsq : sq (sub (pos y) (pos c)) ≠ 0) (hE : sq (sub (pos y) (pos c)) < 32)
    -- the two cut faces
    (hL : lf c y < m.faces.length) (hR : lf y c < m.faces.length) (hLR : lf c y ≠ lf y c)
    (hLa : (Lay (lf c y)).a = pos c) (hLb : (Lay (lf c y)).b = pos y)
    (hRa : (Lay (lf y c)).a = pos y) (hRb : (Lay (lf y c)).b = pos c)
    (hV0 : V (lf c y) 0 = u (lf c y) c) (hV1 : V (lf c y) 1 = u (lf c y) y)
    (hW0 : V (lf y c) 0 = u (lf y c) y) (hW1 : V (lf y c) 1 = u (lf y c) c)
    (lam : Rat) (hl0 : 0 < lam) (hl1 : lam < 1) (hlμ : lam * (1536 * Fb) ≤ μ)
    (hA0 : Adm H2W.e0) (hA1 : Adm H2W.e1) (hA2 : Adm H2W.e2) (hAL : Adm (1 - lam, lam, 0))
    (hAR : Adm (lam, 1 - lam, 0))
    (hccwL : 0 < orient (X (lf c y)).a (X (lf c y)).b (X (lf c y)).c)
    (hccwR : 0 < orient (X (lf y c)).a (X (lf y c)).b (X (lf y c)).c)
    (hsL1 : C < Dval Lay (lf c y) (lf y c) H2W.e1 H2W.e2 (lam, 1 - lam, 0))
    (hsL2 : C < Dval Lay (lf c y) (lf y c) H2W.e2 H2W.e0 (lam, 1 - lam, 0))
    (hsR1 : C < Dval Lay (lf y c) (lf c y) H2W.e1 H2W.e2 (1 - lam, lam, 0))
    (hsR2 : C < Dval Lay (lf y c) (lf c y) H2W.e2 H2W.e0 (1 - lam, lam, 0))
    -- the score (to be supplied with `y ∈ candidates c` from the first conclusion of `HU.desc_mask_dec`)
    (hqx : y ∈ G4.candidates c → qS pos u lf nb S (sub (pos y) (pos c)) (pos c) ≤ -μ)
    (hK : lsum S (fun z => kap pos u lf z (nb z)) ≤ 24 * Fb) :
    MaskAdapter.check m mask = false := by
  have hcand := (HU.desc_mask_dec N mask o c y hc h3 ho hdec hpar hfree hreach).1
  have hx : c ∈ S := (hSd c).mpr Reach.refl
  have hy : y ∉ S := fun h => hacyc ((hSd y).mp h)
  have hhinge : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = c ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w := by
    intro z hz w hw hwS hzw
    apply hglue z hz w hw
    intro hK
    by_cases hyx : z = y ∧ w = c
    · exact hwS (hyx.2 ▸ hx)
    · exact hwS ((hSd w).mpr (Reach.step ((hSd z).mp hz) ⟨hK, by
        rintro (h | h)
        · exact hzw h
        · exact hyx h⟩))
  exact root_reject_F m mask X Lay hu V Adm C Γ μ Fb hT hμ hF hΓ pos u lf S hSn nb hnb hcyc hsym c y hx hy
    hxy hhinge hint hsq hE hL hR hLR hLa hLb hRa hRb hV0 hV1 hW0 hW1 lam hl0 hl1 hlμ hA0 hA1 hA2 hAL hAR
    hccwL hccwR hsL1 hsL2 hsR1 hsR2 (hqx hcand) hK

end ConvexUnfolding.SectionI.Fib.RM
