module

public import ConvexUnfolding.Nets.Fibers.RootMask
public import ConvexUnfolding.Nets.Fibers.FiberReduction

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `H2aSpec` and `H2bSpec` from per-root geometric data

Definitions (hypothesis bundles, all `Prop`; nothing is assumed about them):
* `H1Root N mask c y`: the H1 consequences in the form proposed by H1C (the design notes
  §3): no stop vertex among the descendants, a stop vertex reachable, and `y ∉ Desc` (acyclicity);
* `RootGeom N mask c y m`: the geometric parameters of `RM.root_reject_mask` (development,
  `MaskUnfolding`, Theorem T as `CorTF m.faces.length`, the descendant list, the disk data, the two
  cut faces, side reserves, the score and curvature bounds);
* `RootData N mask c m := ∃ y, Kmask N mask c y ∧ H1Root N mask c y ∧ RootGeom N mask c y m`;
* `CutData m mask`: the parameters of `RM.root_reject_F` for some cut edge (used for H2'(b)).

Proved:
* `combinatorics_of_check`: from `CheckSpec` and `DecodedSpec`, an accepted mask has a
  three-root cut source word and a decoded exterior part, in the vocabulary of `RM` (`srcPart (3N)
  (srcPos N)`, `extPart 2697 (extPos N)`, `N = srcN x`);
* `check_false_of_rootData`, `check_false_of_cutData`;
* `h2a_of_rootData`: **`H2aSpec mesh`** from `CheckSpec`, `DecodedSpec` and, for
  every accepted mask with an owner word whose root-0 load is `≥ T+1` (root-1 load `≥ 2T+1`, an owner
  `2`), `RootData` at root `0` (`1`, `2`);
* `h2b_of_cutData`: **`H2bSpec mesh`** from `CutData` for every accepted mask with a bad block.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.HR

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Fib.L43 ConvexUnfolding.SectionI.Fib.MC
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.CountingSimplePadding Complexity

/-- H1 consequences at root `c` with parent `y` (H1C's proposed form). -/
def H1Root (N : Nat) (mask : List Bool) (c y : Nat) : Prop :=
  (∀ w, Desc (Kmask N mask) c y w → stopB w = false) ∧
  (∃ r, stopB r = true ∧ Reach (Kmask N mask) c r) ∧ ¬ Desc (Kmask N mask) c y y

/-- The geometric parameters of `RM.root_reject_mask` at root `c` with parent `y`. -/
def RootGeom (N : Nat) (mask : List Bool) (c y : Nat) (m : MaskAdapter.Mesh) : Prop :=
  ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (Adm : Rat × Rat × Rat → Prop)
    (C Γ μ Fb : Rat) (S : List Nat) (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (lf : Nat → Nat → Nat) (nb : Nat → List Nat) (lam : Rat),
    MaskUnfolding m mask X ∧ CorTF m.faces.length X Lay V Adm C Γ ∧ 0 < μ ∧ 1 ≤ Fb ∧ 2 * Γ < μ ∧
    S.Nodup ∧ (∀ w, w ∈ S ↔ Desc (Kmask N mask) c y w) ∧
    (∀ z ∈ S, (nb z).Nodup) ∧ (∀ z ∈ S, Cyclic lf z (nb z)) ∧
    (∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w) ∧ y ∈ nb c ∧
    (∀ z ∈ S, ∀ w ∈ nb z, ¬ Kmask N mask z w →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w) ∧
    (∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w) ∧
    sq (sub (pos y) (pos c)) ≠ 0 ∧ sq (sub (pos y) (pos c)) < 32 ∧
    lf c y < m.faces.length ∧ lf y c < m.faces.length ∧ lf c y ≠ lf y c ∧
    (Lay (lf c y)).a = pos c ∧ (Lay (lf c y)).b = pos y ∧
    (Lay (lf y c)).a = pos y ∧ (Lay (lf y c)).b = pos c ∧
    V (lf c y) 0 = u (lf c y) c ∧ V (lf c y) 1 = u (lf c y) y ∧
    V (lf y c) 0 = u (lf y c) y ∧ V (lf y c) 1 = u (lf y c) c ∧
    0 < lam ∧ lam < 1 ∧ lam * (1536 * Fb) ≤ μ ∧
    Adm H2W.e0 ∧ Adm H2W.e1 ∧ Adm H2W.e2 ∧ Adm (1 - lam, lam, 0) ∧ Adm (lam, 1 - lam, 0) ∧
    0 < orient (X (lf c y)).a (X (lf c y)).b (X (lf c y)).c ∧
    0 < orient (X (lf y c)).a (X (lf y c)).b (X (lf y c)).c ∧
    C < Dval Lay (lf c y) (lf y c) H2W.e1 H2W.e2 (lam, 1 - lam, 0) ∧
    C < Dval Lay (lf c y) (lf y c) H2W.e2 H2W.e0 (lam, 1 - lam, 0) ∧
    C < Dval Lay (lf y c) (lf c y) H2W.e1 H2W.e2 (1 - lam, lam, 0) ∧
    C < Dval Lay (lf y c) (lf c y) H2W.e2 H2W.e0 (1 - lam, lam, 0) ∧
    (y ∈ G4.candidates c → qS pos u lf nb S (sub (pos y) (pos c)) (pos c) ≤ -μ) ∧
    lsum S (fun z => kap pos u lf z (nb z)) ≤ 24 * Fb

/-- Per-root data: a parent edge, the H1 consequences and the geometric parameters. -/
def RootData (N : Nat) (mask : List Bool) (c : Nat) (m : MaskAdapter.Mesh) : Prop :=
  ∃ y, Kmask N mask c y ∧ H1Root N mask c y ∧ RootGeom N mask c y m

/-- The parameters of `RM.root_reject_F` for some cut edge `x → y`. -/
def CutData (m : MaskAdapter.Mesh) (mask : List Bool) : Prop :=
  ∃ (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (Adm : Rat × Rat × Rat → Prop)
    (C Γ μ Fb : Rat) (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)
    (S : List Nat) (nb : Nat → List Nat) (x y : Nat) (lam : Rat),
    MaskUnfolding m mask X ∧ CorTF m.faces.length X Lay V Adm C Γ ∧ 0 < μ ∧ 1 ≤ Fb ∧ 2 * Γ < μ ∧
    S.Nodup ∧ (∀ z ∈ S, (nb z).Nodup) ∧ (∀ z ∈ S, Cyclic lf z (nb z)) ∧
    (∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w) ∧ x ∈ S ∧ y ∉ S ∧ y ∈ nb x ∧
    (∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = x ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w) ∧
    (∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w) ∧
    sq (sub (pos y) (pos x)) ≠ 0 ∧ sq (sub (pos y) (pos x)) < 32 ∧
    lf x y < m.faces.length ∧ lf y x < m.faces.length ∧ lf x y ≠ lf y x ∧
    (Lay (lf x y)).a = pos x ∧ (Lay (lf x y)).b = pos y ∧
    (Lay (lf y x)).a = pos y ∧ (Lay (lf y x)).b = pos x ∧
    V (lf x y) 0 = u (lf x y) x ∧ V (lf x y) 1 = u (lf x y) y ∧
    V (lf y x) 0 = u (lf y x) y ∧ V (lf y x) 1 = u (lf y x) x ∧
    0 < lam ∧ lam < 1 ∧ lam * (1536 * Fb) ≤ μ ∧
    Adm H2W.e0 ∧ Adm H2W.e1 ∧ Adm H2W.e2 ∧ Adm (1 - lam, lam, 0) ∧ Adm (lam, 1 - lam, 0) ∧
    0 < orient (X (lf x y)).a (X (lf x y)).b (X (lf x y)).c ∧
    0 < orient (X (lf y x)).a (X (lf y x)).b (X (lf y x)).c ∧
    C < Dval Lay (lf x y) (lf y x) H2W.e1 H2W.e2 (lam, 1 - lam, 0) ∧
    C < Dval Lay (lf x y) (lf y x) H2W.e2 H2W.e0 (lam, 1 - lam, 0) ∧
    C < Dval Lay (lf y x) (lf x y) H2W.e1 H2W.e2 (1 - lam, lam, 0) ∧
    C < Dval Lay (lf y x) (lf x y) H2W.e2 H2W.e0 (1 - lam, lam, 0) ∧
    qS pos u lf nb S (sub (pos y) (pos x)) (pos x) ≤ -μ ∧
    lsum S (fun z => kap pos u lf z (nb z)) ≤ 24 * Fb

theorem check_false_of_cutData (m : MaskAdapter.Mesh) (mask : List Bool) (h : CutData m mask) :
    MaskAdapter.check m mask = false := by
  obtain ⟨X, Lay, V, Adm, C, Γ, μ, Fb, pos, u, lf, S, nb, x, y, lam, hu, hT, hμ, hF, hΓ, hS, hnb, hcyc,
    hsym, hx, hy, hxy, hhinge, hint, hsq, hE, hL, hR, hLR, hLa, hLb, hRa, hRb, hV0, hV1, hW0, hW1,
    hl0, hl1, hlμ, hA0, hA1, hA2, hAL, hAR, hccwL, hccwR, hsL1, hsL2, hsR1, hsR2, hqx, hK⟩ := h
  exact RM.root_reject_F m mask X Lay hu V Adm C Γ μ Fb hT hμ hF hΓ pos u lf S hS nb hnb hcyc hsym x y
    hx hy hxy hhinge hint hsq hE hL hR hLR hLa hLb hRa hRb hV0 hV1 hW0 hW1 lam hl0 hl1 hlμ hA0 hA1 hA2
    hAL hAR hccwL hccwR hsL1 hsL2 hsR1 hsR2 hqx hK

theorem check_false_of_rootData (N : Nat) (o : List Nat) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (m : MaskAdapter.Mesh) (mask : List Bool)
    (h3 : ThreeRootCut N (srcPart (3*N) (ExteriorMesh.srcPos N) mask))
    (ho : IsOwnerWord N (srcPart (3*N) (ExteriorMesh.srcPos N) mask) o)
    (hdec : ExteriorDecode.decode N (extPart 2697 (ExteriorMesh.extPos N) mask) = true)
    (h : RootData N mask c m) : MaskAdapter.check m mask = false := by
  obtain ⟨y, hpar, ⟨hfree, hreach, hacyc⟩, X, Lay, V, Adm, C, Γ, μ, Fb, S, pos, u, lf, nb, lam, hu, hT, hμ,
    hF, hΓ, hSn, hSd, hnb, hcyc, hsym, hxy, hglue, hint, hsq, hE, hL, hR, hLR, hLa, hLb, hRa, hRb, hV0,
    hV1, hW0, hW1, hl0, hl1, hlμ, hA0, hA1, hA2, hAL, hAR, hccwL, hccwR, hsL1, hsL2, hsR1, hsR2, hqx,
    hK⟩ := h
  exact RM.root_reject_mask N o c y hc m mask h3 ho hdec hpar hfree hreach hacyc X Lay hu V Adm C Γ μ Fb
    hT hμ hF hΓ S hSn hSd pos u lf nb hnb hcyc hsym hxy hglue hint hsq hE hL hR hLR hLa hLb hRa hRb hV0
    hV1 hW0 hW1 lam hl0 hl1 hlμ hA0 hA1 hA2 hAL hAR hccwL hccwR hsL1 hsL2 hsR1 hsR2 hqx hK

/-- An accepted mask has a three-root cut source word and a decoded exterior part. -/
theorem combinatorics_of_check (mesh : W → MaskAdapter.Mesh) (geo : W → W → Bool)
    (hCheck : CheckSpec mesh geo) (hDec : DecodedSpec mesh)
    (x : W) (src : BinarySource.Source) (hp : BinarySource.parse x = some src) (m : W)
    (hm : m.length = (mesh x).edges.length) (hc : MaskAdapter.check (mesh x) m = true) :
    srcOf src (layoutOf x) m = srcPart (3*srcN x) (ExteriorMesh.srcPos (srcN x)) m ∧
    ThreeRootCut (srcN x) (srcPart (3*srcN x) (ExteriorMesh.srcPos (srcN x)) m) ∧
    ExteriorDecode.decode (srcN x) (extPart 2697 (ExteriorMesh.extPos (srcN x)) m) = true := by
  have hN1 : 1≤3*(BinarySource.compileSource src).triples := ExteriorCount.nSrc_pos x src hp
  have en := srcN_of_parse hp
  have hFr : FrameIncidence (3*(BinarySource.compileSource src).triples) (layoutOf x).nQ Kext
      (layoutOf x).extEnds (layoutOf x).port (layoutOf x).portOuter := by
    simp only [layoutOf,ExteriorCount.layout,Kext,en]
    exact ExteriorMesh.frame_incidence _ hN1
  have hd0 := hDec x src hp m hm hc
  have hDF : DecodedForest (3*(BinarySource.compileSource src).triples) (layoutOf x).nQ Kext
      (layoutOf x).extEnds (layoutOf x).port (layoutOf x).portOuter (extPart Kext (layoutOf x).extPos m) := by
    have hd := hd0
    simp only [layoutOf,ExteriorCount.layout,Kext,en] at hd ⊢
    exact ExteriorDecode.decode_sound _ hN1 _ hd
  obtain ⟨hft,_⟩ := (hCheck x src hp m hm).mp hc
  have hsl : (srcOf src (layoutOf x) m).length=3*(3*(BinarySource.compileSource src).triples) := by
    simp [srcPart]
  have hpt := (gluing hN1 hFr hDF hsl).mp hft
  have h3 := (source_patch_duality _ _ hsl).mp hpt
  have hs : srcOf src (layoutOf x) m = srcPart (3*srcN x) (ExteriorMesh.srcPos (srcN x)) m := by
    simp only [srcOf, layoutOf, ExteriorCount.layout, en]
  refine ⟨hs, ?_, ?_⟩
  · rw [← hs, en]; exact h3
  · simpa only [layoutOf, ExteriorCount.layout, Kext] using hd0

/-- **`H2aSpec` from per-root data** (FHT Theorem H2 case (a) at `X_0`, `X_1`, `X_2`). -/
theorem h2a_of_rootData (mesh : W → MaskAdapter.Mesh) (geo : W → W → Bool)
    (hCheck : CheckSpec mesh geo) (hDec : DecodedSpec mesh)
    (hD0 : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length →
      MaskAdapter.check (mesh x) m = true → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      (BinarySource.compileSource src).target + 1 ≤
        SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==0)) →
      RootData (srcN x) m 0 (mesh x))
    (hD1 : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length →
      MaskAdapter.check (mesh x) m = true → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      2*(BinarySource.compileSource src).target + 1 ≤
        SATWeights.choose (BinarySource.compileSource src).weights (o.map (fun v => v==1)) →
      RootData (srcN x) m 1 (mesh x))
    (hD2 : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length →
      MaskAdapter.check (mesh x) m = true → ∀ o,
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      ∀ i, i < 3*(BinarySource.compileSource src).triples → o.getD i 0 = 2 →
      RootData (srcN x) m 2 (mesh x)) :
    H2aSpec mesh := by
  have key : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length →
      ∀ o, IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m) o →
      ∀ c, (c = 0 ∨ c = 1 ∨ c = 2) →
      (MaskAdapter.check (mesh x) m = true → RootData (srcN x) m c (mesh x)) →
      MaskAdapter.check (mesh x) m = false := by
    intro x src hp m hm o ho c hc hD
    cases hck : MaskAdapter.check (mesh x) m
    · rfl
    · obtain ⟨hs, h3, hdec⟩ := combinatorics_of_check mesh geo hCheck hDec x src hp m hm hck
      have en := srcN_of_parse hp
      rw [hs, ← en] at ho
      have h := check_false_of_rootData (srcN x) o c hc (mesh x) m h3 ho hdec (hD hck)
      rw [hck] at h; exact h
  apply Asm.h2a_of_rejections mesh
  · intro x src hp m hm o ho hl
    exact key x src hp m hm o ho 0 (Or.inl rfl) (fun hck => hD0 x src hp m hm hck o ho hl)
  · intro x src hp m hm o ho hl
    exact key x src hp m hm o ho 1 (Or.inr (Or.inl rfl)) (fun hck => hD1 x src hp m hm hck o ho hl)
  · intro x src hp m hm o ho i hi h2
    exact key x src hp m hm o ho 2 (Or.inr (Or.inr rfl)) (fun hck => hD2 x src hp m hm hck o ho i hi h2)

/-- **`H2bSpec` from cut data** (FHT Theorem H2 case (b), AMB Lemma 4.8). -/
theorem h2b_of_cutData (mesh : W → MaskAdapter.Mesh)
    (hDb : ∀ x src, BinarySource.parse x = some src → ∀ m : W, m.length = (mesh x).edges.length →
      MaskAdapter.check (mesh x) m = true →
      ∀ ss : List Bool, ss.length = (BinarySource.compileSource src).triples →
      IsOwnerWord (3*(BinarySource.compileSource src).triples) (srcOf src (layoutOf x) m)
        (CountingPadding.owners (liftBits ss)) →
      ∀ t, t < (BinarySource.compileSource src).triples →
      ((srcOf src (layoutOf x) m).drop (9*t)).take 9 = badBlock (ss.getD t false) →
      CutData (mesh x) m) :
    H2bSpec mesh := by
  apply Asm.h2b_of_rejections mesh
  intro x src hp m hm ss hss ho t ht hb
  cases hck : MaskAdapter.check (mesh x) m
  · rfl
  · have h := check_false_of_cutData (mesh x) m (hDb x src hp m hm hck ss hss ho t ht hb)
    rw [hck] at h; exact h

end ConvexUnfolding.SectionI.Fib.HR
