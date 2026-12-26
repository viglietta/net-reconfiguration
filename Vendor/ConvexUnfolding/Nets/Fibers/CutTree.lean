module

public import ConvexUnfolding.Nets.Fibers.CutPerm
public import ConvexUnfolding.Nets.Fibers.H2FromRoots
public import ConvexUnfolding.Nets.TheoremT.Discharge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Development data bundles in the checker's tree indexing; H2'(a1), H2'(b) from them

**Indexing.** `trIn m mask = records m (traversal m mask)` is the input of the deterministic
checker; `trF m mask` is its length (number of tree faces). Faces are named by their tree index and
corners by the checker's stored order — exactly the setting of TT's `corT_con_body` /
`corT_con_body2` (`TreeGlued F parent left right Bod`). So TT's `F` is `trF m mask`; nothing has to
be related to `m.faces.length` (the module `ConvexUnfolding.Nets.Fibers.CutPerm` explains why the mesh-numbered bundles
`HR.CutData`/`HR.RootGeom` cannot be instantiated: sorted facet corners).

Definitions (hypothesis bundles, `Prop`):
* `DevData m mask X Lay V Bw C Γ`: TT's side, `Unfolding (trIn m mask) X` and
  `CorTF (trF m mask) X Lay V (AdmW Bw) C Γ`;
* `CutCore m mask X Lay V Bw C Γ`: FIB's side of one cut edge (disk data, Lemma H2.1 inputs, the two
  cut faces with arbitrary corner positions `sL`, `sR`, side reserves with threshold `C`, the score
  and `Σκ ≤ 24F`);
* `RootCoreT N mask c m X Lay V Bw C Γ`: the same at the root `X_c` of a decoded mask (descendant
  list, gluing across retained labels, score conditional on Lemma 4.3);
* `CutDataT`, `RootDataT`: `∃` development data and core;
* `C1`, `C2`, `G`: the thresholds of `corT_con_body` (`power(25+2·LF)·tSched`) and of TT2's
  `corT_con_body2` (`tSched·(XCO P Bw Rr D o + Γ)`), and `Γ = GammaFHT …`;
  `CutDataT1/2`, `RootDataT1/2`: the bundles with these thresholds.

Proved:
* `cut_reject_tree`, `check_false_of_core`, `check_false_of_cutDataT` (FHT Theorem H2, tree indexing);
* `root_reject_tree`, `check_false_of_rootDataT` (Theorem H2 at a root of a decoded mask);
* `h2a_of_rootDataT`, `h2b_of_cutDataT`: **`H2aSpec`/`H2bSpec`** from the tree-indexed bundles;
* `cutDataT_of_1`, `cutDataT_of_2`, `rootDataT_of_1`, `rootDataT_of_2`; `devData_of_tt`
  (TT's conclusion at `F = trF m mask` plus TT's S6 unfolding is `DevData`);
* labelled translations: `uOf_corner`, `edgeCompat_of_strain`, `glue_of_hinge`, `cyclic_comp`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.CT

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.Fib.CP
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Fib.L43 ConvexUnfolding.SectionI.Fib.MC
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.CountingSimplePadding Complexity

/-! ## 1. Tree indexing and the bundles -/

def trIn (m : MaskAdapter.Mesh) (mask : List Bool) : DeterministicTreeChecker.Input :=
  MaskAdapter.records m (MaskAdapter.traversal m mask)

def trF (m : MaskAdapter.Mesh) (mask : List Bool) : Nat := (trIn m mask).length

/-- **TT's side**: an unfolding of the checker records and Corollary T for it. -/
def DevData (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Bw C Γ : Rat) : Prop :=
  Unfolding (trIn m mask) X ∧ CorTF (trF m mask) X Lay V (AdmW Bw) C Γ

/-- **FIB's side of one cut edge** `x → y` (tree-indexed faces, any corner positions). -/
def CutCore (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Bw C Γ : Rat) : Prop :=
  ∃ (μ Fb : Rat) (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)
    (S : List Nat) (nb : Nat → List Nat) (x y : Nat) (lam : Rat) (sL sR : P3),
    0 < μ ∧ 1 ≤ Fb ∧ 2 * Γ < μ ∧
    S.Nodup ∧ (∀ z ∈ S, (nb z).Nodup) ∧ (∀ z ∈ S, Cyclic lf z (nb z)) ∧
    (∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w) ∧ x ∈ S ∧ y ∉ S ∧ y ∈ nb x ∧
    (∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = x ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w) ∧
    (∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w) ∧
    sq (sub (pos y) (pos x)) ≠ 0 ∧ sq (sub (pos y) (pos x)) < 32 ∧
    lf x y < trF m mask ∧ lf y x < trF m mask ∧ lf x y ≠ lf y x ∧ Perm3 sL ∧ Perm3 sR ∧
    corner (Lay (lf x y)) sL.1 = pos x ∧ corner (Lay (lf x y)) sL.2.1 = pos y ∧
    corner (Lay (lf y x)) sR.1 = pos y ∧ corner (Lay (lf y x)) sR.2.1 = pos x ∧
    V (lf x y) sL.1 = u (lf x y) x ∧ V (lf x y) sL.2.1 = u (lf x y) y ∧
    V (lf y x) sR.1 = u (lf y x) y ∧ V (lf y x) sR.2.1 = u (lf y x) x ∧
    0 < lam ∧ lam < 1 ∧ lam * (1536 * Fb) ≤ μ ∧ 1 ≤ Bw ∧
    0 < orient (corner (X (lf x y)) sL.1) (corner (X (lf x y)) sL.2.1) (corner (X (lf x y)) sL.2.2) ∧
    0 < orient (corner (X (lf y x)) sR.1) (corner (X (lf y x)) sR.2.1) (corner (X (lf y x)) sR.2.2) ∧
    C < Dval Lay (lf x y) (lf y x) (place sL H2W.e1) (place sL H2W.e2) (place sR (lam, 1 - lam, 0)) ∧
    C < Dval Lay (lf x y) (lf y x) (place sL H2W.e2) (place sL H2W.e0) (place sR (lam, 1 - lam, 0)) ∧
    C < Dval Lay (lf y x) (lf x y) (place sR H2W.e1) (place sR H2W.e2) (place sL (1 - lam, lam, 0)) ∧
    C < Dval Lay (lf y x) (lf x y) (place sR H2W.e2) (place sR H2W.e0) (place sL (1 - lam, lam, 0)) ∧
    qS pos u lf nb S (sub (pos y) (pos x)) (pos x) ≤ -μ ∧
    lsum S (fun z => kap pos u lf z (nb z)) ≤ 24 * Fb

/-- Weights with `0 ≤ λ ≤ 1` are admissible once `1 ≤ Bw`. -/
theorem admW_edge (Bw lam : Rat) (hB : 1 ≤ Bw) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    AdmW Bw (lam, 1 - lam, 0) := by
  refine ⟨by unfold Bary; simp only; grind, ?_⟩
  unfold bmass; simp only
  rw [Rat.abs_of_nonneg h0, Rat.abs_of_nonneg (by grind), Rat.abs_of_nonneg (Rat.le_refl)]; grind

theorem admW_e (Bw : Rat) (hB : 1 ≤ Bw) :
    AdmW Bw H2W.e0 ∧ AdmW Bw H2W.e1 ∧ AdmW Bw H2W.e2 := by
  have z : (0 : Rat).abs = 0 := Rat.abs_of_nonneg (Rat.le_refl)
  have o : (1 : Rat).abs = 1 := Rat.abs_of_nonneg (by decide)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Bary, bmass, H2W.e0, H2W.e1, H2W.e2, z, o] <;> grind

/-- **FHT Theorem H2 in the tree indexing** (Lemma H2.1, the H2 step, Theorem T as `CorTF`, the cut
edge at any two corners of either face). -/
theorem cut_reject_tree (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Bw C Γ : Rat) (hD : DevData m mask X Lay V Bw C Γ)
    (μ Fb : Rat) (hμ : 0 < μ) (hF : 1 ≤ Fb) (hΓ : 2 * Γ < μ)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)
    (S : List Nat) (hS : S.Nodup) (nb : Nat → List Nat)
    (hnb : ∀ z ∈ S, (nb z).Nodup) (hcyc : ∀ z ∈ S, Cyclic lf z (nb z))
    (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (x y : Nat) (hx : x ∈ S) (hy : y ∉ S) (hxy : y ∈ nb x)
    (hhinge : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = x ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w)
    (hsq : sq (sub (pos y) (pos x)) ≠ 0) (hE : sq (sub (pos y) (pos x)) < 32)
    (hL : lf x y < trF m mask) (hR : lf y x < trF m mask) (hLR : lf x y ≠ lf y x)
    (sL sR : P3) (hpL : Perm3 sL) (hpR : Perm3 sR)
    (hLa : corner (Lay (lf x y)) sL.1 = pos x) (hLb : corner (Lay (lf x y)) sL.2.1 = pos y)
    (hRa : corner (Lay (lf y x)) sR.1 = pos y) (hRb : corner (Lay (lf y x)) sR.2.1 = pos x)
    (hV0 : V (lf x y) sL.1 = u (lf x y) x) (hV1 : V (lf x y) sL.2.1 = u (lf x y) y)
    (hW0 : V (lf y x) sR.1 = u (lf y x) y) (hW1 : V (lf y x) sR.2.1 = u (lf y x) x)
    (lam : Rat) (hl0 : 0 < lam) (hl1 : lam < 1) (hlμ : lam * (1536 * Fb) ≤ μ) (hB : 1 ≤ Bw)
    (hccwL : 0 < orient (corner (X (lf x y)) sL.1) (corner (X (lf x y)) sL.2.1) (corner (X (lf x y)) sL.2.2))
    (hccwR : 0 < orient (corner (X (lf y x)) sR.1) (corner (X (lf y x)) sR.2.1) (corner (X (lf y x)) sR.2.2))
    (hsL1 : C < Dval Lay (lf x y) (lf y x) (place sL H2W.e1) (place sL H2W.e2) (place sR (lam, 1 - lam, 0)))
    (hsL2 : C < Dval Lay (lf x y) (lf y x) (place sL H2W.e2) (place sL H2W.e0) (place sR (lam, 1 - lam, 0)))
    (hsR1 : C < Dval Lay (lf y x) (lf x y) (place sR H2W.e1) (place sR H2W.e2) (place sL (1 - lam, lam, 0)))
    (hsR2 : C < Dval Lay (lf y x) (lf x y) (place sR H2W.e2) (place sR H2W.e0) (place sL (1 - lam, lam, 0)))
    (hqx : qS pos u lf nb S (sub (pos y) (pos x)) (pos x) ≤ -μ)
    (hK : lsum S (fun z => kap pos u lf z (nb z)) ≤ 24 * Fb) :
    MaskAdapter.check m mask = false := by
  obtain ⟨hu, hT⟩ := hD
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
  -- the permuted layout and field at the two cut faces
  have hsig := sig2_perm (lf x y) (lf y x) sL sR hpL hpR
  have e1 := sig2_L (lf x y) (lf y x) sL sR
  have e2 := sig2_R (lf x y) (lf y x) sL sR hLR
  have hLa' : (pX (sig2 (lf x y) (lf y x) sL sR) Lay (lf x y)).a = pos x := by unfold pX pt; rw [e1]; exact hLa
  have hLb' : (pX (sig2 (lf x y) (lf y x) sL sR) Lay (lf x y)).b = pos y := by unfold pX pt; rw [e1]; exact hLb
  have hRa' : (pX (sig2 (lf x y) (lf y x) sL sR) Lay (lf y x)).a = pos y := by unfold pX pt; rw [e2]; exact hRa
  have hRb' : (pX (sig2 (lf x y) (lf y x) sL sR) Lay (lf y x)).b = pos x := by unfold pX pt; rw [e2]; exact hRb
  have hV0' : pV (sig2 (lf x y) (lf y x) sL sR) V (lf x y) 0 = u (lf x y) x := by
    unfold pV; rw [e1]; exact hV0
  have hV1' : pV (sig2 (lf x y) (lf y x) sL sR) V (lf x y) 1 = u (lf x y) y := by
    unfold pV; rw [e1]; exact hV1
  have hW0' : pV (sig2 (lf x y) (lf y x) sL sR) V (lf y x) 0 = u (lf y x) y := by
    unfold pV; rw [e2]; exact hW0
  have hW1' : pV (sig2 (lf x y) (lf y x) sL sR) V (lf y x) 1 = u (lf y x) x := by
    unfold pV; rw [e2]; exact hW1
  have kL : D1val Lay V (lf x y) (lf y x) (place sL H2W.e0) (place sL H2W.e1) (place sR (lam, 1 - lam, 0)) =
      D1val (pX (sig2 (lf x y) (lf y x) sL sR) Lay) (pV (sig2 (lf x y) (lf y x) sL sR) V) (lf x y) (lf y x)
        H2W.e0 H2W.e1 (lam, 1 - lam, 0) := by
    rw [D1val_pt _ _ _ _ _ (hsig _) (hsig _), e1, e2]
  have kR : D1val Lay V (lf y x) (lf x y) (place sR H2W.e0) (place sR H2W.e1) (place sL (1 - lam, lam, 0)) =
      D1val (pX (sig2 (lf x y) (lf y x) sL sR) Lay) (pV (sig2 (lf x y) (lf y x) sL sR) V) (lf y x) (lf x y)
        H2W.e0 H2W.e1 (1 - lam, lam, 0) := by
    rw [D1val_pt _ _ _ _ _ (hsig _) (hsig _), e1, e2]
  have hcutL := H2W.cut_row μ Γ
    (D1val Lay V (lf x y) (lf y x) (place sL H2W.e0) (place sL H2W.e1) (place sR (lam, 1 - lam, 0))) (by
    rw [kL, d1_cut_L pos u _ _ (lf x y) (lf y x) x y hLa' hLb' hRa' hRb' hV0' hV1' hW0' hW1' lam]
    exact hD1) hΓ
  have hcutR := H2W.cut_row μ Γ
    (D1val Lay V (lf y x) (lf x y) (place sR H2W.e0) (place sR H2W.e1) (place sL (1 - lam, lam, 0))) (by
    rw [kR, d1_cut_R pos u _ _ (lf x y) (lf y x) x y hLa' hLb' hRa' hRb' hV0' hV1' hW0' hW1' lam]
    exact hD1) hΓ
  obtain ⟨hA0, hA1, hA2⟩ := admW_e Bw hB
  have hov := cut_witness_perm (trF m mask) X Lay V (AdmW Bw) C Γ hT
    (fun s w hs h => admW_place Bw s w hs h) (lf x y) (lf y x) hL hR hLR sL sR hpL hpR lam hl0 hl1
    hA0 hA1 hA2 (admW_edge Bw (1 - lam) hB (by grind) (by grind) |> fun h => by
      have : (1 - lam, 1 - (1 - lam), (0 : Rat)) = (1 - lam, lam, 0) := by
        simp only [Prod.mk.injEq]; grind
      rw [this] at h; exact h)
    (admW_edge Bw lam hB (Rat.le_of_lt hl0) (Rat.le_of_lt hl1))
    ⟨by rw [hRa, hLb], by rw [hRb, hLa]⟩ hccwL hccwR hcutL hcutR hsL1 hsL2 hsR1 hsR2
  exact check_false_of_tree_overlap m mask X hu hov

theorem check_false_of_core (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Bw C Γ : Rat) (hD : DevData m mask X Lay V Bw C Γ)
    (h : CutCore m mask X Lay V Bw C Γ) : MaskAdapter.check m mask = false := by
  obtain ⟨μ, Fb, pos, u, lf, S, nb, x, y, lam, sL, sR, hμ, hF, hΓ, hS, hnb, hcyc, hsym, hx, hy, hxy,
    hhinge, hint, hsq, hE, hL, hR, hLR, hpL, hpR, hLa, hLb, hRa, hRb, hV0, hV1, hW0, hW1, hl0, hl1, hlμ,
    hB, hccwL, hccwR, hsL1, hsL2, hsR1, hsR2, hqx, hK⟩ := h
  exact cut_reject_tree m mask X Lay V Bw C Γ hD μ Fb hμ hF hΓ pos u lf S hS nb hnb hcyc hsym x y hx hy
    hxy hhinge hint hsq hE hL hR hLR sL sR hpL hpR hLa hLb hRa hRb hV0 hV1 hW0 hW1 lam hl0 hl1 hlμ hB
    hccwL hccwR hsL1 hsL2 hsR1 hsR2 hqx hK

/-- Cut data in the tree indexing: development data (TT) and the core (FIB). -/
def CutDataT (m : MaskAdapter.Mesh) (mask : List Bool) : Prop :=
  ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (Bw C Γ : Rat),
    DevData m mask X Lay V Bw C Γ ∧ CutCore m mask X Lay V Bw C Γ

theorem check_false_of_cutDataT (m : MaskAdapter.Mesh) (mask : List Bool) (h : CutDataT m mask) :
    MaskAdapter.check m mask = false := by
  obtain ⟨X, Lay, V, Bw, C, Γ, hD, hc⟩ := h
  exact check_false_of_core m mask X Lay V Bw C Γ hD hc

/-! ## 2. Theorem H2 at a root of a decoded mask -/

/-- FIB's side at the root `X_c` with parent `y` (descendant list, gluing across retained labels). -/
def RootCoreT (N : Nat) (mask : List Bool) (c y : Nat) (m : MaskAdapter.Mesh) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Bw C Γ : Rat) : Prop :=
  ∃ (μ Fb : Rat) (S : List Nat) (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (lf : Nat → Nat → Nat) (nb : Nat → List Nat) (lam : Rat) (sL sR : P3),
    0 < μ ∧ 1 ≤ Fb ∧ 2 * Γ < μ ∧
    S.Nodup ∧ (∀ w, w ∈ S ↔ Desc (Kmask N mask) c y w) ∧
    (∀ z ∈ S, (nb z).Nodup) ∧ (∀ z ∈ S, Cyclic lf z (nb z)) ∧
    (∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w) ∧ y ∈ nb c ∧
    (∀ z ∈ S, ∀ w ∈ nb z, ¬ Kmask N mask z w →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w) ∧
    (∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w) ∧
    sq (sub (pos y) (pos c)) ≠ 0 ∧ sq (sub (pos y) (pos c)) < 32 ∧
    lf c y < trF m mask ∧ lf y c < trF m mask ∧ lf c y ≠ lf y c ∧ Perm3 sL ∧ Perm3 sR ∧
    corner (Lay (lf c y)) sL.1 = pos c ∧ corner (Lay (lf c y)) sL.2.1 = pos y ∧
    corner (Lay (lf y c)) sR.1 = pos y ∧ corner (Lay (lf y c)) sR.2.1 = pos c ∧
    V (lf c y) sL.1 = u (lf c y) c ∧ V (lf c y) sL.2.1 = u (lf c y) y ∧
    V (lf y c) sR.1 = u (lf y c) y ∧ V (lf y c) sR.2.1 = u (lf y c) c ∧
    0 < lam ∧ lam < 1 ∧ lam * (1536 * Fb) ≤ μ ∧ 1 ≤ Bw ∧
    0 < orient (corner (X (lf c y)) sL.1) (corner (X (lf c y)) sL.2.1) (corner (X (lf c y)) sL.2.2) ∧
    0 < orient (corner (X (lf y c)) sR.1) (corner (X (lf y c)) sR.2.1) (corner (X (lf y c)) sR.2.2) ∧
    C < Dval Lay (lf c y) (lf y c) (place sL H2W.e1) (place sL H2W.e2) (place sR (lam, 1 - lam, 0)) ∧
    C < Dval Lay (lf c y) (lf y c) (place sL H2W.e2) (place sL H2W.e0) (place sR (lam, 1 - lam, 0)) ∧
    C < Dval Lay (lf y c) (lf c y) (place sR H2W.e1) (place sR H2W.e2) (place sL (1 - lam, lam, 0)) ∧
    C < Dval Lay (lf y c) (lf c y) (place sR H2W.e2) (place sR H2W.e0) (place sL (1 - lam, lam, 0)) ∧
    (y ∈ G4.candidates c → qS pos u lf nb S (sub (pos y) (pos c)) (pos c) ≤ -μ) ∧
    lsum S (fun z => kap pos u lf z (nb z)) ≤ 24 * Fb

/-- Per-root data in the tree indexing. -/
def RootDataT (N : Nat) (mask : List Bool) (c : Nat) (m : MaskAdapter.Mesh) : Prop :=
  ∃ y, Kmask N mask c y ∧ HR.H1Root N mask c y ∧
    ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (Bw C Γ : Rat),
      DevData m mask X Lay V Bw C Γ ∧ RootCoreT N mask c y m X Lay V Bw C Γ

theorem check_false_of_rootDataT (N : Nat) (o : List Nat) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (m : MaskAdapter.Mesh) (mask : List Bool)
    (h3 : ThreeRootCut N (srcPart (3*N) (ExteriorMesh.srcPos N) mask))
    (ho : IsOwnerWord N (srcPart (3*N) (ExteriorMesh.srcPos N) mask) o)
    (hdec : ExteriorDecode.decode N (extPart 2697 (ExteriorMesh.extPos N) mask) = true)
    (h : RootDataT N mask c m) : MaskAdapter.check m mask = false := by
  obtain ⟨y, hpar, ⟨hfree, hreach, hacyc⟩, X, Lay, V, Bw, C, Γ, hD, μ, Fb, S, pos, u, lf, nb, lam, sL, sR,
    hμ, hF, hΓ, hSn, hSd, hnb, hcyc, hsym, hxy, hglue, hint, hsq, hE, hL, hR, hLR, hpL, hpR, hLa, hLb,
    hRa, hRb, hV0, hV1, hW0, hW1, hl0, hl1, hlμ, hB, hccwL, hccwR, hsL1, hsL2, hsR1, hsR2, hqx, hK⟩ := h
  have hcand := (HU.desc_mask_dec N mask o c y hc h3 ho hdec hpar hfree hreach).1
  have hx : c ∈ S := (hSd c).mpr Reach.refl
  have hy : y ∉ S := fun h => hacyc ((hSd y).mp h)
  have hhinge : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = c ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w := by
    intro z hz w hw hwS hzw
    apply hglue z hz w hw
    intro hKm
    by_cases hyx : z = y ∧ w = c
    · exact hwS (hyx.2 ▸ hx)
    · exact hwS ((hSd w).mpr (Reach.step ((hSd z).mp hz) ⟨hKm, by
        rintro (h | h)
        · exact hzw h
        · exact hyx h⟩))
  exact cut_reject_tree m mask X Lay V Bw C Γ hD μ Fb hμ hF hΓ pos u lf S hSn nb hnb hcyc hsym c y hx hy
    hxy hhinge hint hsq hE hL hR hLR sL sR hpL hpR hLa hLb hRa hRb hV0 hV1 hW0 hW1 lam hl0 hl1 hlμ hB
    hccwL hccwR hsL1 hsL2 hsR1 hsR2 (hqx hcand) hK

/-! ## 3. `H2aSpec`, `H2bSpec` from the tree-indexed bundles -/

/-- **`H2aSpec` from tree-indexed per-root data.** -/
theorem h2a_of_rootDataT (mesh : W → MaskAdapter.Mesh) (geo : W → W → Bool)
    (hCheck : CheckSpec mesh geo) (hDec : DecodedSpec mesh)
    (hD0 : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length →
      MaskAdapter.check (mesh x) m = true → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      (BinarySource.compileSource src).target + 1 ≤
        SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0)) →
      RootDataT (srcN x) m 0 (mesh x))
    (hD1 : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length →
      MaskAdapter.check (mesh x) m = true → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      2*(BinarySource.compileSource src).target + 1 ≤
        SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1)) →
      RootDataT (srcN x) m 1 (mesh x))
    (hD2 : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length →
      MaskAdapter.check (mesh x) m = true → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      ∀ i, i < 3*(BinarySource.compileSource src).triples → o.getD i 0 = 2 →
      RootDataT (srcN x) m 2 (mesh x)) :
    H2aSpec mesh := by
  have key : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length →
      ∀ o, IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      ∀ c, (c = 0 ∨ c = 1 ∨ c = 2) →
      (MaskAdapter.check (mesh x) m = true → RootDataT (srcN x) m c (mesh x)) →
      MaskAdapter.check (mesh x) m = false := by
    intro x src hp m hm o ho c hc hD
    cases hck : MaskAdapter.check (mesh x) m
    · rfl
    · obtain ⟨hs, h3, hdec⟩ := HR.combinatorics_of_check mesh geo hCheck hDec x src hp m hm hck
      have en := srcN_of_parse hp
      rw [hs, ← en] at ho
      have h := check_false_of_rootDataT (srcN x) o c hc (mesh x) m h3 ho hdec (hD hck)
      rw [hck] at h; exact h
  apply Asm.h2a_of_rejections mesh
  · intro x src hp m hm o ho hl
    exact key x src hp m hm o ho 0 (Or.inl rfl) (fun hck => hD0 x src hp m hm hck o ho hl)
  · intro x src hp m hm o ho hl
    exact key x src hp m hm o ho 1 (Or.inr (Or.inl rfl)) (fun hck => hD1 x src hp m hm hck o ho hl)
  · intro x src hp m hm o ho i hi h2
    exact key x src hp m hm o ho 2 (Or.inr (Or.inr rfl)) (fun hck => hD2 x src hp m hm hck o ho i hi h2)

/-- **`H2bSpec` from tree-indexed cut data** (FHT Theorem H2 case (b), AMB Lemma 4.8). -/
theorem h2b_of_cutDataT (mesh : W → MaskAdapter.Mesh)
    (hDb : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length →
      MaskAdapter.check (mesh x) m = true →
      ∀ ss : List Bool, ss.length = (BinarySource.compileSource src).triples →
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m)
        (CountingPadding.owners (liftBits ss)) →
      ∀ t, t < (BinarySource.compileSource src).triples →
      ((srcOf src (layoutOf x) m).drop (9*t)).take 9 = badBlock (ss.getD t false) →
      CutDataT (mesh x) m) :
    H2bSpec mesh := by
  apply Asm.h2b_of_rejections mesh
  intro x src hp m hm ss hss ho t ht hb
  cases hck : MaskAdapter.check (mesh x) m
  · rfl
  · have h := check_false_of_cutDataT (mesh x) m (hDb x src hp m hm hck ss hss ho t ht hb)
    rw [hck] at h; exact h

/-! ## 4. The thresholds of TT's two published Corollary T statements -/

/-- `Γ` of Corollary T (ii) (both TT statements). -/
def G (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) : Rat :=
  GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T

/-- Threshold of Corollary T (i) in `corT_con_body` (§4; numerically unsatisfiable for large `A`). -/
def C1 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) : Rat :=
  power (25+2*bitLength (1799+2*(schedP H x o).N))*tSched H x

/-- Threshold of Corollary T (i) in TT2's `corT_con_body2` (§5). -/
def C2 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (P Bw Rr : Rat) (D : Nat) : Rat :=
  tSched H x*(XCO P Bw Rr D o+G H x o)

/-- **What TT supplies, form 2:** an unfolding of the checker records (TT S6) and the conclusion of
`corT_con_body2` at `F = trF m mask`. -/
def DevData2 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (P Bw Rr : Rat) (D : Nat)
    (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) :
    Prop := DevData m mask X Lay V Bw (C2 H x o P Bw Rr D) (G H x o)

/-- **What TT supplies, form 1** (`corT_con_body`, kept alongside). -/
def DevData1 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw : Rat)
    (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) :
    Prop := DevData m mask X Lay V Bw (C1 H x o) (G H x o)

/-- TT's two conclusions (each at `F = trF m mask`) are exactly `DevData` with their thresholds. -/
theorem devData_of_tt2 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (P Bw Rr : Rat)
    (D : Nat) (m : MaskAdapter.Mesh) (mask : List Bool) (Bod Lay : Nat → Triangle Rat)
    (U : Nat → Fin 3 → Point Rat) (hu : Unfolding (trIn m mask) Bod)
    (hT : CorTF (trF m mask) Bod Lay U (AdmW Bw)
      (tSched H x*(XCO P Bw Rr D o+GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T))
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T)) :
    DevData2 H x o P Bw Rr D m mask Bod Lay U := ⟨hu, hT⟩

theorem devData_of_tt1 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw : Rat)
    (m : MaskAdapter.Mesh) (mask : List Bool) (Bod Lay : Nat → Triangle Rat)
    (U : Nat → Fin 3 → Point Rat) (hu : Unfolding (trIn m mask) Bod)
    (hT : CorTF (trF m mask) Bod Lay U (AdmW Bw) (power (25+2*bitLength (1799+2*(schedP H x o).N))*tSched H x)
      (GammaFHT (gammaExponent (schedP H x o)) (schedP H x o).N (schedP H x o).T)) :
    DevData1 H x o Bw m mask Bod Lay U := ⟨hu, hT⟩

/-- Cut data with TT2's threshold: the side reserves read `tSched·(XCO + Γ) < D0`. -/
def CutDataT2 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (P Bw Rr : Rat) (D : Nat)
    (m : MaskAdapter.Mesh) (mask : List Bool) : Prop :=
  ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat),
    DevData2 H x o P Bw Rr D m mask X Lay V ∧ CutCore m mask X Lay V Bw (C2 H x o P Bw Rr D) (G H x o)

def CutDataT1 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw : Rat)
    (m : MaskAdapter.Mesh) (mask : List Bool) : Prop :=
  ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat),
    DevData1 H x o Bw m mask X Lay V ∧ CutCore m mask X Lay V Bw (C1 H x o) (G H x o)

theorem cutDataT_of_2 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (P Bw Rr : Rat) (D : Nat)
    (m : MaskAdapter.Mesh) (mask : List Bool) (h : CutDataT2 H x o P Bw Rr D m mask) : CutDataT m mask := by
  obtain ⟨X, Lay, V, hD, hc⟩ := h; exact ⟨X, Lay, V, _, _, _, hD, hc⟩

theorem cutDataT_of_1 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw : Rat)
    (m : MaskAdapter.Mesh) (mask : List Bool) (h : CutDataT1 H x o Bw m mask) : CutDataT m mask := by
  obtain ⟨X, Lay, V, hD, hc⟩ := h; exact ⟨X, Lay, V, _, _, _, hD, hc⟩

def RootDataT2 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (P Bw Rr : Rat) (D : Nat)
    (N : Nat) (mask : List Bool) (c : Nat) (m : MaskAdapter.Mesh) : Prop :=
  ∃ y, Kmask N mask c y ∧ HR.H1Root N mask c y ∧ ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat),
    DevData2 H x o P Bw Rr D m mask X Lay V ∧ RootCoreT N mask c y m X Lay V Bw (C2 H x o P Bw Rr D) (G H x o)

def RootDataT1 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw : Rat)
    (N : Nat) (mask : List Bool) (c : Nat) (m : MaskAdapter.Mesh) : Prop :=
  ∃ y, Kmask N mask c y ∧ HR.H1Root N mask c y ∧ ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat),
    DevData1 H x o Bw m mask X Lay V ∧ RootCoreT N mask c y m X Lay V Bw (C1 H x o) (G H x o)

theorem rootDataT_of_2 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (P Bw Rr : Rat)
    (D : Nat) (N : Nat) (mask : List Bool) (c : Nat) (m : MaskAdapter.Mesh)
    (h : RootDataT2 H x o P Bw Rr D N mask c m) : RootDataT N mask c m := by
  obtain ⟨y, h1, h2, X, Lay, V, hD, hc⟩ := h; exact ⟨y, h1, h2, X, Lay, V, _, _, _, hD, hc⟩

theorem rootDataT_of_1 (H : W → Nat) (x : W) (o : SectionD.BinarySourceAssembly.Output) (Bw : Rat)
    (N : Nat) (mask : List Bool) (c : Nat) (m : MaskAdapter.Mesh)
    (h : RootDataT1 H x o Bw N mask c m) : RootDataT N mask c m := by
  obtain ⟨y, h1, h2, X, Lay, V, hD, hc⟩ := h; exact ⟨y, h1, h2, X, Lay, V, _, _, _, hD, hc⟩

/-! ## 5. Labelled translations of the disk hypotheses from TT's first-order field -/

/-- The vertex form of a corner-value field: `u i v = V i k` for the corner `k` of tree face `i`
labelled `v` (`lab i k`). -/
def uOf (lab : Nat → Fin 3 → Nat) (V : Nat → Fin 3 → Point Rat) (i v : Nat) : Point Rat :=
  V i (if lab i 0 = v then 0 else if lab i 1 = v then 1 else 2)

theorem uOf_corner (lab : Nat → Fin 3 → Nat) (V : Nat → Fin 3 → Point Rat) (i : Nat)
    (hd : lab i 0 ≠ lab i 1 ∧ lab i 1 ≠ lab i 2 ∧ lab i 0 ≠ lab i 2) (k : Fin 3) :
    uOf lab V i (lab i k) = V i k := by
  unfold uOf
  rcases fin3 k with rfl | rfl | rfl
  · simp
  · simp [hd.1]
  · simp [hd.2.1, hd.2.2]

/-- **`EdgeCompat` from TT's `FieldStrain`** with vertex heights `Hgt i k = h (lab i k)` and the
labelled layout `Lay i k = pos (lab i k)`: at an edge `zw` whose two faces are tree faces carrying
`z, w` at corners `kz, kw` (resp. `kz', kw'`). -/
theorem edgeCompat_of_strain (F : Nat) (Lay : Nat → Triangle Rat) (lab : Nat → Fin 3 → Nat)
    (V : Nat → Fin 3 → Point Rat) (pos : Nat → Point Rat) (h : Nat → Rat) (lf : Nat → Nat → Nat)
    (hS : FieldStrain F Lay (fun i k => h (lab i k)) 0 V)
    (hL : ∀ i, i < F → ∀ k, corner (Lay i) k = pos (lab i k))
    (hd : ∀ i, i < F → lab i 0 ≠ lab i 1 ∧ lab i 1 ≠ lab i 2 ∧ lab i 0 ≠ lab i 2)
    (z w : Nat) (kz kw kz' kw' : Fin 3)
    (hA : lf z w < F) (hB : lf w z < F)
    (hz : lab (lf z w) kz = z) (hw : lab (lf z w) kw = w) (hz' : lab (lf w z) kz' = z)
    (hw' : lab (lf w z) kw' = w) (hsq : sq (sub (pos w) (pos z)) ≠ 0) :
    EdgeCompat pos (uOf lab V) lf z w := by
  have a1 := uOf_corner lab V _ (hd _ hA) kz
  have a2 := uOf_corner lab V _ (hd _ hA) kw
  have b1 := uOf_corner lab V _ (hd _ hB) kz'
  have b2 := uOf_corner lab V _ (hd _ hB) kw'
  rw [hz] at a1; rw [hw] at a2; rw [hz'] at b1; rw [hw'] at b2
  have sA := hS (lf z w) hA kz kw
  have sB := hS (lf w z) hB kz' kw'
  simp only [hL _ hA, hL _ hB, Rat.zero_mul, Rat.add_zero] at sA sB
  rw [hz, hw] at sA; rw [hz', hw'] at sB
  apply compat_of_strain pos (uOf lab V) lf h z w hsq
  · rw [a1, a2]; exact sA
  · rw [b1, b2]; exact sB

/-- **Hinge equalities from TT's `FieldGlued`** at a tree hinge: if `{lf z w, lf w z}` is a tree
child `i` and its parent, and the child's hinge corners `0, 1` carry the labels of the parent's
corners `left i`, `right i`, the two faces' fields agree at both ends. -/
theorem glue_of_hinge (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (lab : Nat → Fin 3 → Nat) (V : Nat → Fin 3 → Point Rat) (hG : FieldGlued F parent left right V)
    (hd : ∀ i, i < F → lab i 0 ≠ lab i 1 ∧ lab i 1 ≠ lab i 2 ∧ lab i 0 ≠ lab i 2)
    (hdp : ∀ i, i < F → 0 < i → parent i < F)
    (i : Nat) (hi0 : 0 < i) (hiF : i < F)
    (hl : lab (parent i) (left i) = lab i 0) (hr : lab (parent i) (right i) = lab i 1)
    (a b : Nat) (hab : (a = lab i 0 ∧ b = lab i 1) ∨ (a = lab i 1 ∧ b = lab i 0)) :
    uOf lab V i a = uOf lab V (parent i) a ∧ uOf lab V i b = uOf lab V (parent i) b := by
  have hp := hdp i hiF hi0
  have g := hG i hi0 hiF
  have e0 : uOf lab V i (lab i 0) = uOf lab V (parent i) (lab i 0) := by
    rw [uOf_corner lab V i (hd i hiF), ← hl, uOf_corner lab V _ (hd _ hp)]; exact g.1
  have e1 : uOf lab V i (lab i 1) = uOf lab V (parent i) (lab i 1) := by
    rw [uOf_corner lab V i (hd i hiF), ← hr, uOf_corner lab V _ (hd _ hp)]; exact g.2
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨e0, e1⟩
  · exact ⟨e1, e0⟩

/-- A closed star stays closed after renumbering the faces (e.g. full-mesh index → tree index). -/
theorem cyclic_comp (g : Nat → Nat) (lf : Nat → Nat → Nat) (z : Nat) (l : List Nat)
    (h : Cyclic lf z l) : Cyclic (fun a b => g (lf a b)) z l := by
  intro q hq; show g (lf q.2 z) = g (lf z q.1); rw [h q hq]

end ConvexUnfolding.SectionI.Fib.CT
