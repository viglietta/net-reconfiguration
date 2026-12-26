module

public import ConvexUnfolding.Nets.Fibers.CutTree
public import ConvexUnfolding.Nets.Fibers.DiskSource
public import ConvexUnfolding.Nets.Fibers.SourcePlacementFacts

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# H2'(b): the cut core of a bad block (root `U`, `Desc(U) = {U, L}`), every `N`

A bad block (`DoubletClassification.badBlock s`, cuts `{UL, RU}` and the singleton spoke) has the
doublet `U = A_k`, `L = A_{k+1}` (`k = 3t` for `s = true`, root `R = X_0`; `k = 3t+1` for
`s = false`, root `R = X_1`): in the cut forest `R — U — L` with `L` a leaf. FHT Theorem H2 is
applied at the cut edge `U → R` with `S = Desc(U) = [U, L]`; the score is
`q(U) = κ_L e·(p_U − p_L) = −κ_L y_U (y_U − y_L)` (AMB Lemma 4.8), and `Place.lemma48_lean` bounds
it by `−μ_b`, `μ_b = 2^-863·(w/ν)·z = 2^(-863-L)/(NT²)`.

Definitions:
* `CutDev … pos u lf S nb x y μ`: the development data at one cut edge (TT's side of `CT.CutCore`
  apart from `DevData`: the two tree faces `lf x y`, `lf y x` and their corner positions, corner
  bindings of `Lay` and `V`, orientation of the developed faces, the side reserves `C < D0`,
  `λ` with `λ·1536·F ≤ μ`, `1 ≤ Bw`, and `Σκ ≤ 24F`);
* `muB N T L = (1/2^863)·((ν/T)/ν)·zOf N T L`.

Proved:
* `cutCore_of`: `CutDev` + disk data + score + `0 < μ`, `2Γ < μ` ⇒ `CT.CutCore`;
* `gamma_mu_b`: `865 + L ≤ γ` ⇒ `2·GammaFHT γ N T < muB N T L` (the H2-side line of
  `HSchedule.gamma_lines`, `864 + L < γ`, is this hypothesis);
* `score_pair`: the score of `S = [U, L]` at `p_U` along `e = p_R − p_U` is `−κ_L y_U (y_U − y_L)`;
* `sourceY_le_one`;
* `cutCore_badBlock`: **for every `N ≥ k+2` and both roots `R ∈ {X_0, X_1}`**, with `lf` the
  source-patch faces `DS.lfP` renumbered by any `g` (full-mesh index → tree index), `nb = DS.nbS N`,
  the source positions `(O_x, y_k)`, `(O_x, y_{k+1})` of the Lean reference, `κ_L > ν/(2T)`, equal
  normal strain on `UL`, and the hinge equalities at the five retained edges, `CutDev` with
  `μ = muB` gives `CT.CutCore … (GammaFHT γ N T)`. Together with `CT.DevData` this is
  `CT.CutDataT`, the input of `CT.h2b_of_cutDataT`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.CB

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.Fib.CP ConvexUnfolding.SectionI.Fib.CT
open ConvexUnfolding.SectionC
open SourcePlacement SourcePlacementInputs SourceCurvatureMargin

/-- TT's side at one cut edge `x → y` (besides `DevData`). -/
def CutDev (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Bw C : Rat) (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (lf : Nat → Nat → Nat) (S : List Nat) (nb : Nat → List Nat) (x y : Nat) (μ : Rat) : Prop :=
  ∃ (Fb lam : Rat) (sL sR : P3), 1 ≤ Fb ∧ lsum S (fun z => kap pos u lf z (nb z)) ≤ 24 * Fb ∧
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
    C < Dval Lay (lf y x) (lf x y) (place sR H2W.e2) (place sR H2W.e0) (place sL (1 - lam, lam, 0))

theorem cutCore_of (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Bw C Γ μ : Rat) (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (lf : Nat → Nat → Nat) (S : List Nat) (nb : Nat → List Nat) (x y : Nat)
    (hμ : 0 < μ) (hΓ : 2 * Γ < μ) (hS : S.Nodup) (hnb : ∀ z ∈ S, (nb z).Nodup)
    (hcyc : ∀ z ∈ S, Cyclic lf z (nb z)) (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (hx : x ∈ S) (hy : y ∉ S) (hxy : y ∈ nb x)
    (hhinge : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z = x ∧ w = y) →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w)
    (hsq : sq (sub (pos y) (pos x)) ≠ 0) (hE : sq (sub (pos y) (pos x)) < 32)
    (hqx : qS pos u lf nb S (sub (pos y) (pos x)) (pos x) ≤ -μ)
    (hdev : CutDev m mask X Lay V Bw C pos u lf S nb x y μ) :
    CutCore m mask X Lay V Bw C Γ := by
  obtain ⟨Fb, lam, sL, sR, hF, hK, hL, hR, hLR, hpL, hpR, hLa, hLb, hRa, hRb, hV0, hV1, hW0, hW1, hl0, hl1,
    hlμ, hB, hccwL, hccwR, hsL1, hsL2, hsR1, hsR2⟩ := hdev
  exact ⟨μ, Fb, pos, u, lf, S, nb, x, y, lam, sL, sR, hμ, hF, hΓ, hS, hnb, hcyc, hsym, hx, hy, hxy, hhinge,
    hint, hsq, hE, hL, hR, hLR, hpL, hpR, hLa, hLb, hRa, hRb, hV0, hV1, hW0, hW1, hl0, hl1, hlμ, hB, hccwL,
    hccwR, hsL1, hsL2, hsR1, hsR2, hqx, hK⟩

/-- `μ_b = 2^-863·(w/ν)·z`, the right side of `Place.lemma48_lean`. -/
def muB (N T L : Nat) : Rat := (1/(2:Rat)^863) * ((nu/(T:Rat))/Scores.nu) * Place.zOf N T L

theorem muB_eq (N T L : Nat) (hN : 0 < N) (hT : 0 < T) :
    muB N T L = 1/((2:Rat)^863 * ((2:Rat)^L * ((N:Rat) * ((T:Rat) * (T:Rat))))) := by
  have hn : (0:Rat) < N := Rat.natCast_pos.mpr hN
  have ht : (0:Rat) < T := Rat.natCast_pos.mpr hT
  have ha : (0:Rat) < (2:Rat)^863 := Rat.pow_pos (by decide)
  have hb : (0:Rat) < (2:Rat)^L := Rat.pow_pos (by decide)
  have hv : (0:Rat) < (2:Rat)^600 := Rat.pow_pos (by decide)
  unfold muB Place.zOf nu Scores.nu
  have : ((1:Rat) / (2:Rat)^600 / (T:Rat)) / (1 / (2:Rat)^600) = 1/(T:Rat) := by
    simp only [Rat.div_def, Rat.one_mul, Rat.inv_inv]
    have : ((2:Rat)^600)⁻¹ * (2:Rat)^600 = 1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt hv)
    grind
  rw [this]
  simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
  grind

theorem muB_pos (N T L : Nat) (hN : 0 < N) (hT : 0 < T) : 0 < muB N T L := by
  rw [muB_eq N T L hN hT]
  have hn : (0:Rat) < N := Rat.natCast_pos.mpr hN
  have ht : (0:Rat) < T := Rat.natCast_pos.mpr hT
  have ha : (0:Rat) < (2:Rat)^863 := Rat.pow_pos (by decide)
  have hb : (0:Rat) < (2:Rat)^L := Rat.pow_pos (by decide)
  exact Scores.div_pos' (by decide) (Rat.mul_pos ha (Rat.mul_pos hb (Rat.mul_pos hn (Rat.mul_pos ht ht))))

/-- The H2-side row: `2Γ < μ_b` once `865 + L ≤ γ`. -/
theorem gamma_mu_b (g N T L : Nat) (hg : 865 + L ≤ g) (hN : 0 < N) (hT : 0 < T) :
    2 * GammaFHT g N T < muB N T L := by
  rw [muB_eq N T L hN hT]
  have hn : (0:Rat) < N := Rat.natCast_pos.mpr hN
  have ht : (0:Rat) < T := Rat.natCast_pos.mpr hT
  have ha : (0:Rat) < (2:Rat)^863 := Rat.pow_pos (by decide)
  have hb : (0:Rat) < (2:Rat)^L := Rat.pow_pos (by decide)
  have hq : (0:Rat) < (N:Rat) * ((T:Rat) * (T:Rat)) := Rat.mul_pos hn (Rat.mul_pos ht ht)
  generalize hQ : (N:Rat) * ((T:Rat) * (T:Rat)) = Q at hq ⊢
  have hP : 4 * ((2:Rat)^863 * (2:Rat)^L) ≤ DyadicBounds.power g := by
    have h1 := DyadicBounds.power_mono (865 + L) g hg
    have h2 : DyadicBounds.power (865 + L) = 4 * ((2:Rat)^863 * (2:Rat)^L) := by
      have h4 : DyadicBounds.power 2 = 4 := by unfold DyadicBounds.power; decide +kernel
      rw [DyadicBounds.power_add, show (865:Nat) = 863 + 2 from rfl, DyadicBounds.power_add, h4]
      unfold DyadicBounds.power; grind
    grind
  have hx0 : 0 < 4 * ((2:Rat)^863 * (2:Rat)^L) * Q := Rat.mul_pos (by grind) hq
  have hle := one_div_anti _ _ hx0 (Rat.mul_le_mul_of_nonneg_right hP (Rat.le_of_lt hq))
  unfold GammaFHT
  have e1 : 1 / (4 * ((2:Rat)^863 * (2:Rat)^L) * Q) * 4 = 1 / ((2:Rat)^863 * ((2:Rat)^L * Q)) := by
    simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]
    have : (4:Rat)⁻¹ * 4 = 1 := Rat.inv_mul_cancel _ (by decide)
    grind
  have hpos : 0 < 1 / ((2:Rat)^863 * ((2:Rat)^L * Q)) :=
    Scores.div_pos' (by decide) (Rat.mul_pos ha (Rat.mul_pos hb hq))
  grind

theorem sourceY_le_one (N T L i : Nat) (hN : 0 < N) (hT : 0 < T) (_hi : i ≤ N) : literalSourceY N T L i ≤ 1 := by
  have hr0 := Place.ratio_nonneg i N hN
  have he0 := Place.epsilon_nonneg T L hT
  have hc0 : 0 < centerY := by unfold centerY delta; decide +kernel
  have hc1 : centerY ≤ 1 := by unfold centerY delta; decide +kernel
  have hm := Rat.mul_nonneg he0 hr0
  have hm2 := Rat.mul_nonneg hm (Rat.le_of_lt hc0)
  unfold literalSourceY
  grind

/-- The score of `S = [U, L]` at `p_U` along `e = p_R − p_U`. -/
theorem score_pair (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)
    (nb : Nat → List Nat) (U L r : Nat) (ox rx yU yL : Rat) (hpU : pos U = (ox, yU)) (hpL : pos L = (ox, yL))
    (hpR : pos r = (rx, 0)) :
    qS pos u lf nb [U, L] (sub (pos r) (pos U)) (pos U) = -(kap pos u lf L (nb L) * yU * (yU - yL)) := by
  unfold qS
  simp only [lsum, dot, sub, hpU, hpL, hpR]
  grind

theorem self_not_mem (N k : Nat) : 285+k ∉ DS.nbS N (285+k) := by
  unfold DS.nbS DS.prevS
  split <;> split <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega

/-- **H2'(b) cut core of a bad block, every `N`.** -/
theorem cutCore_badBlock (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (Bw C : Rat) (N T Lb g : Nat) (hN : 0 < N) (hT : 0 < T)
    (hg : 865 + Lb ≤ g) (k r : Nat) (hk : k + 2 ≤ N) (hr : r = 0 ∨ r = 1)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (rest : Nat → Nat → Nat) (gi : Nat → Nat)
    (ox rx : Rat) (hpU : pos (285+k) = (ox, literalSourceY N T Lb k))
    (hpL : pos (285+k+1) = (ox, literalSourceY N T Lb (k+1))) (hpR : pos r = (rx, 0))
    (hrx : -1 ≤ rx - ox ∧ rx - ox ≤ 1)
    (hhinge : ∀ z ∈ [285+k, 285+k+1], ∀ w ∈ DS.nbS N z, w ∉ [285+k, 285+k+1] → ¬(z = 285+k ∧ w = r) →
      u (gi (DS.lfP N rest z w)) z = u (gi (DS.lfP N rest w z)) z ∧
      u (gi (DS.lfP N rest z w)) w = u (gi (DS.lfP N rest w z)) w)
    (hcU : EdgeCompat pos u (fun a b => gi (DS.lfP N rest a b)) (285+k) (285+k+1))
    (hcL : EdgeCompat pos u (fun a b => gi (DS.lfP N rest a b)) (285+k+1) (285+k))
    (hκ : halfMass T < kap pos u (fun a b => gi (DS.lfP N rest a b)) (285+k+1) (DS.nbS N (285+k+1)))
    (hdev : CutDev m mask X Lay V Bw C pos u (fun a b => gi (DS.lfP N rest a b)) [285+k, 285+k+1]
      (DS.nbS N) (285+k) r (muB N T Lb)) :
    CutCore m mask X Lay V Bw C (GammaFHT g N T) := by
  have hk0 : k < N := by omega
  have hk1 : k + 1 < N := by omega
  have hr2 := DS.not_src_root k r hr
  apply cutCore_of m mask X Lay V Bw C (GammaFHT g N T) (muB N T Lb) pos u _ [285+k, 285+k+1] (DS.nbS N)
    (285+k) r (muB_pos N T Lb hN hT) (gamma_mu_b g N T Lb hg hN hT)
  · refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact DS.nbS_nodup N k
    · exact DS.nbS_nodup N (k+1)
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact cyclic_comp gi _ _ _ (DS.cyc_src N rest k hk0)
    · exact cyclic_comp gi _ _ _ (DS.cyc_src N rest (k+1) hk1)
  · intro z hz w hw _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hw
    have hs := DS.sym_src N k hk1
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
    · omega
    · exact hs.2
    · exact hs.1
    · omega
  · simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  · rcases hr with rfl | rfl
    · exact (DS.root_mem_nbS N k).1
    · exact (DS.root_mem_nbS N k).2
  · exact hhinge
  · intro z hz w hw hwS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hwS
    rcases hz with rfl | rfl <;> rcases hwS with rfl | rfl
    · exact absurd hw (self_not_mem N k)
    · exact hcU
    · exact hcL
    · exact absurd hw (self_not_mem N (k+1))
  · have hy0 := Place.sourceY_gt N T Lb k hN hT (by omega)
    have hd : (0:Rat) < delta / 2 := by unfold delta; decide +kernel
    rw [hpR, hpU]; simp only [sq, dot, sub]
    have := Asm.sqr_nonneg (rx - ox)
    intro h
    have h2 : (0:Rat) < literalSourceY N T Lb k * literalSourceY N T Lb k :=
      Rat.mul_pos (by grind) (by grind)
    grind
  · have hy0 := Place.sourceY_gt N T Lb k hN hT (by omega)
    have hd : (0:Rat) < delta / 2 := by unfold delta; decide +kernel
    have hy1 := sourceY_le_one N T Lb k hN hT (by omega)
    rw [hpR, hpU]; simp only [sq, dot, sub]
    have a1 : (rx - ox) * (rx - ox) ≤ 1 := by
      by_cases h : 0 ≤ rx - ox
      · have := Rat.mul_le_mul_of_nonneg_left hrx.2 h; grind
      · have h' : rx - ox ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
        have := Rat.mul_le_mul_of_nonneg_left (show -(rx - ox) ≤ 1 by grind) (show 0 ≤ -(rx - ox) by grind)
        grind
    have a2 : literalSourceY N T Lb k * literalSourceY N T Lb k ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_left hy1 (show 0 ≤ literalSourceY N T Lb k by grind); grind
    grind
  · rw [score_pair pos u _ (DS.nbS N) (285+k) (285+k+1) r ox rx _ _ hpU hpL hpR]
    have h48 := Place.lemma48_lean N T Lb k hN hT (by omega) _ hκ
    unfold muB; grind
  · exact hdev

end ConvexUnfolding.SectionI.Fib.CB
