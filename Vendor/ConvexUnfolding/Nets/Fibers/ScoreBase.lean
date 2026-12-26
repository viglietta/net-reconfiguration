module

public import ConvexUnfolding.Nets.Fibers.ScoreSource
public import ConvexUnfolding.Nets.Heights.ReliefSelection

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The baseline term of the score at a root (AMB Lemma 4.4, `C_c`)

AMB §4.4: "The baseline, if present, contributes `λ_c b_c e·D_c ≤ (ντ_c + η) e·D_c`." Here:

* `base_pos` (`decide +kernel` on the footprint table): the baseline vertex `C_c = baseOf c`
  (`78, 79, 148`) is `X_c − λ_c (O − X_c)` with `λ_c = ReliefSelection.baselineLambda c`
  (`ε/4, 1, 1`), so `e·(p_c − p_{C_c}) = λ_c·e·D_c`;
* `hatConst_eq` (`decide +kernel`): for the stellar birth of `C_c` in its parent face
  (`(0,9,3)`, `(1,5,6)`, `(2,6,7)`, the Lean plan order, `ReliefSelection.baselinePlan_recipes`),
  `½ Σ det(u_i, u_{i+1}) = 1/baselineFactor c`, the `u_i` being the gradients of the hat function of
  `C_c` on its three faces (`hatGrad`): AMB Lemma 6.2(1), `1/C = 1/(2|a2|β_aβ_bβ_c)`;
* `curv_stellar3`: if the first-order field on the three faces at a degree-3 vertex has the gradient
  form of `Hol.kap_gradient` with gradients `g₀ + R·u_i` (a stellar birth of relief `R` in a flat
  face), then `kap = R²·½Σdet(u_i,u_{i+1})` (no linear term, as HGT's `stellar_curvature`);
  `base_curv`: at `C_c` with the footprint positions, `kap = R²/baselineFactor c`;
* `baselineRelief_sq`: the selected baseline relief satisfies `R² ≤ factor_c·desired_c` (floor
  square root);
* `base_term`: with `κ_{C_c} = R²/factor_c`, `R² ≤ factor_c·desired_c` and `e·D_c > 0`:
  `κ_{C_c}·e·(p_c − p_{C_c}) ≤ (ν τ_c + η_T)·e·D_c` — the bound `B` of `SS.score_split`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.SBase

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.ReliefSelection (baselineLambda baselineFactor desired baselineLoad eta
  baselineRelief baselinePrecision)

/-! ## 1. Footprint facts at the baseline vertices -/

/-- Gradient of the hat function that is `1` at `C` and `0` at `a`, `b`. -/
def hatGrad (C a b : Point Rat) : Point Rat :=
  ((a.2 - b.2) / det (sub a C) (sub b C), (b.1 - a.1) / det (sub a C) (sub b C))

/-- Parents of the baseline birth of root `c` (Lean plan order). -/
def baseParents : Nat → Nat × Nat × Nat
  | 0 => (0, 9, 3)
  | 1 => (1, 5, 6)
  | _ => (2, 6, 7)

/-- `½ Σ det(u_i, u_{i+1})` for the faces `(p2,p0,C), (p0,p1,C), (p1,p2,C)`. -/
def stellarK (pC p0 p1 p2 : Point Rat) : Rat :=
  (det (hatGrad pC p2 p0) (hatGrad pC p0 p1) + det (hatGrad pC p0 p1) (hatGrad pC p1 p2) +
    det (hatGrad pC p1 p2) (hatGrad pC p2 p0)) / 2

def hatConst (c : Nat) : Rat :=
  stellarK (G4.pt (L43.baseOf c)) (G4.pt (baseParents c).1) (G4.pt (baseParents c).2.1) (G4.pt (baseParents c).2.2)

def basePosOK (c : Nat) : Bool :=
  decide (G4.pt (L43.baseOf c) =
    ((G4.pt c).1 - baselineLambda c * (G4.O.1 - (G4.pt c).1), (G4.pt c).2 - baselineLambda c * (G4.O.2 - (G4.pt c).2)))

def hatOK (c : Nat) : Bool := decide (hatConst c = 1 / baselineFactor c)

theorem footprint_ok : (basePosOK 0 && basePosOK 1 && basePosOK 2 && hatOK 0 && hatOK 1 && hatOK 2) = true := by
  decide +kernel

theorem base_pos (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    G4.pt (L43.baseOf c) =
      ((G4.pt c).1 - baselineLambda c * (G4.O.1 - (G4.pt c).1), (G4.pt c).2 - baselineLambda c * (G4.O.2 - (G4.pt c).2)) := by
  have h := footprint_ok
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, _⟩, _⟩, _⟩ := h
  rcases hc with rfl | rfl | rfl
  · exact of_decide_eq_true h0
  · exact of_decide_eq_true h1
  · exact of_decide_eq_true h2

theorem hatConst_eq (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) : hatConst c = 1 / baselineFactor c := by
  have h := footprint_ok
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, h0⟩, h1⟩, h2⟩ := h
  rcases hc with rfl | rfl | rfl
  · exact of_decide_eq_true h0
  · exact of_decide_eq_true h1
  · exact of_decide_eq_true h2

/-! ## 2. The curvature of a degree-3 stellar birth -/

/-- **Curvature of a stellar birth** from the gradient form (`Hol.kap_gradient`): the faces at `C`
are `F01 = lf C p0 = lf p1 C`, `F12 = lf C p1 = lf p2 C`, `F20 = lf C p2 = lf p0 C`, with gradients
`g₀ + R·hatGrad`. -/
theorem curv_stellar3 (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)
    (C p0 p1 p2 F01 F12 F20 : Nat)
    (h1 : lf C p0 = F01) (h2 : lf p1 C = F01) (h3 : lf C p1 = F12) (h4 : lf p2 C = F12)
    (h5 : lf C p2 = F20) (h6 : lf p0 C = F20)
    (g : Nat → Point Rat) (g0 : Point Rat) (R : Rat) (ωk : Nat → Rat)
    (hg01 : g F01 = add g0 (smul R (hatGrad (pos C) (pos p0) (pos p1))))
    (hg12 : g F12 = add g0 (smul R (hatGrad (pos C) (pos p1) (pos p2))))
    (hg20 : g F20 = add g0 (smul R (hatGrad (pos C) (pos p2) (pos p0))))
    (hsq : ∀ w ∈ [p0, p1, p2], sq (sub (pos w) (pos C)) ≠ 0)
    (hdec : ∀ w ∈ [p0, p1, p2], ∀ F, (F = lf C w ∨ F = lf w C) →
      sub (u F w) (u F C) =
        add (smul (dot (g F) (sub (pos w) (pos C)) / 2) (g F)) (smul (ωk F) (J (sub (pos w) (pos C)))))
    (hgc : ∀ w ∈ [p0, p1, p2], dot (g (lf C w)) (sub (pos w) (pos C)) = dot (g (lf w C)) (sub (pos w) (pos C))) :
    kap pos u lf C [p0, p1, p2] = R * R * stellarK (pos C) (pos p0) (pos p1) (pos p2) := by
  have hcyc : Cyclic lf C [p0, p1, p2] := by
    intro q hq
    simp only [rot1, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show lf p1 C = lf C p0; rw [h1, h2]
    · show lf p2 C = lf C p1; rw [h3, h4]
    · show lf p0 C = lf C p2; rw [h5, h6]
  rw [kap_gradient pos u lf C [p0, p1, p2] hcyc g ωk hsq hdec hgc]
  simp only [lsum, h1, h2, h3, h4, h5, h6, hg01, hg12, hg20]
  unfold stellarK
  generalize hatGrad (pos C) (pos p0) (pos p1) = a
  generalize hatGrad (pos C) (pos p1) (pos p2) = b
  generalize hatGrad (pos C) (pos p2) (pos p0) = d
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨d1, d2⟩ := d; obtain ⟨g1, g2⟩ := g0
  simp only [det, add, smul]
  grind

/-- **The curvature of the baseline vertex** at the footprint positions: `R²/factor_c`. -/
theorem base_curv (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (pos : Nat → Point Rat)
    (hpos : ∀ v, v < 285 → pos v = G4.pt v)
    (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat) (F01 F12 F20 : Nat)
    (h1 : lf (L43.baseOf c) (baseParents c).1 = F01) (h2 : lf (baseParents c).2.1 (L43.baseOf c) = F01)
    (h3 : lf (L43.baseOf c) (baseParents c).2.1 = F12) (h4 : lf (baseParents c).2.2 (L43.baseOf c) = F12)
    (h5 : lf (L43.baseOf c) (baseParents c).2.2 = F20) (h6 : lf (baseParents c).1 (L43.baseOf c) = F20)
    (g : Nat → Point Rat) (g0 : Point Rat) (R : Rat) (ωk : Nat → Rat)
    (hg01 : g F01 = add g0 (smul R (hatGrad (G4.pt (L43.baseOf c)) (G4.pt (baseParents c).1) (G4.pt (baseParents c).2.1))))
    (hg12 : g F12 = add g0 (smul R (hatGrad (G4.pt (L43.baseOf c)) (G4.pt (baseParents c).2.1) (G4.pt (baseParents c).2.2))))
    (hg20 : g F20 = add g0 (smul R (hatGrad (G4.pt (L43.baseOf c)) (G4.pt (baseParents c).2.2) (G4.pt (baseParents c).1))))
    (hsq : ∀ w ∈ [(baseParents c).1, (baseParents c).2.1, (baseParents c).2.2], sq (sub (pos w) (pos (L43.baseOf c))) ≠ 0)
    (hdec : ∀ w ∈ [(baseParents c).1, (baseParents c).2.1, (baseParents c).2.2], ∀ F,
      (F = lf (L43.baseOf c) w ∨ F = lf w (L43.baseOf c)) →
      sub (u F w) (u F (L43.baseOf c)) =
        add (smul (dot (g F) (sub (pos w) (pos (L43.baseOf c))) / 2) (g F))
          (smul (ωk F) (J (sub (pos w) (pos (L43.baseOf c))))))
    (hgc : ∀ w ∈ [(baseParents c).1, (baseParents c).2.1, (baseParents c).2.2],
      dot (g (lf (L43.baseOf c) w)) (sub (pos w) (pos (L43.baseOf c))) =
        dot (g (lf w (L43.baseOf c))) (sub (pos w) (pos (L43.baseOf c)))) :
    kap pos u lf (L43.baseOf c) [(baseParents c).1, (baseParents c).2.1, (baseParents c).2.2] =
      R * R / baselineFactor c := by
  have hlt : L43.baseOf c < 285 ∧ (baseParents c).1 < 285 ∧ (baseParents c).2.1 < 285 ∧ (baseParents c).2.2 < 285 := by
    obtain ⟨_, hb⟩ := HU.rows_of c hc
    unfold L43.baseOf
    rcases hc with rfl | rfl | rfl <;> rcases hb with h | h | h <;> rw [h] <;> simp [baseParents] at h ⊢
  obtain ⟨hC, hp0, hp1, hp2⟩ := hlt
  simp only [(hpos _ hC).symm, (hpos _ hp0).symm, (hpos _ hp1).symm, (hpos _ hp2).symm] at hg01 hg12 hg20
  rw [curv_stellar3 pos u lf _ _ _ _ F01 F12 F20 h1 h2 h3 h4 h5 h6 g g0 R ωk hg01 hg12 hg20 hsq hdec hgc]
  rw [hpos _ hC, hpos _ hp0, hpos _ hp1, hpos _ hp2]
  have := hatConst_eq c hc
  unfold hatConst at this
  rw [this]; simp only [Rat.div_def, Rat.one_mul]

/-! ## 3. The bound on the baseline term -/

theorem baselineFactor_pos (c : Nat) : 0 < baselineFactor c := by
  rcases c with _ | _ | c
  · decide +kernel
  · decide +kernel
  · show 0 < baselineFactor 2; decide +kernel

theorem baselineLambda_pos (c : Nat) : 0 < baselineLambda c := by
  rcases c with _ | c
  · decide +kernel
  · show (0:Rat) < 1; decide

theorem desired_nonneg (c T : Nat) : 0 ≤ desired c T := by
  have hl := baselineLambda_pos c
  have hn : (0:Rat) ≤ ConvexUnfolding.SectionI.ReliefSelection.nu := by
    unfold ConvexUnfolding.SectionI.ReliefSelection.nu; decide +kernel
  have hi : 0 ≤ (64*(T:Rat))⁻¹ := by
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h; simp
    · exact Rat.le_of_lt (Rat.inv_pos.mpr (by have := Rat.natCast_pos.mpr h; grind))
  have he : 0 ≤ eta T := by unfold eta; rw [Rat.div_def]; exact Rat.mul_nonneg hn hi
  have hb : (0:Rat) ≤ (baselineLoad c : Rat) := Rat.natCast_nonneg
  unfold desired
  rw [Rat.div_def]
  exact Rat.mul_nonneg (by have := Rat.mul_nonneg hn hb; grind) (Rat.le_of_lt (Rat.inv_pos.mpr hl))

/-- The selected baseline relief is a floor square root: `R² ≤ factor·desired`. -/
theorem baselineRelief_sq (c T : Nat) :
    baselineRelief c T * baselineRelief c T ≤ baselineFactor c * desired c T := by
  unfold baselineRelief
  exact (ConvexUnfolding.SectionC.SourceRounding.floorSqrt_bounds _ _
    (Rat.mul_nonneg (Rat.le_of_lt (baselineFactor_pos c)) (desired_nonneg c T))).2.1

/-- **The baseline term.** -/
theorem base_term (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (T : Nat) (R : Rat)
    (hR : R * R ≤ baselineFactor c * desired c T) (kC : Rat) (hkC : kC = R * R / baselineFactor c)
    (e : Point Rat) (heD : 0 < dot e (sub G4.O (G4.pt c))) :
    kC * dot e (sub (G4.pt c) (G4.pt (L43.baseOf c))) ≤
      (ConvexUnfolding.SectionI.ReliefSelection.nu * (baselineLoad c : Rat) + eta T) * dot e (sub G4.O (G4.pt c)) := by
  have hp := base_pos c hc
  have hf := baselineFactor_pos c
  have hl := baselineLambda_pos c
  have hdot : dot e (sub (G4.pt c) (G4.pt (L43.baseOf c))) = baselineLambda c * dot e (sub G4.O (G4.pt c)) := by
    rw [hp]; simp only [dot, sub]; grind
  rw [hdot, hkC]
  generalize dot e (sub G4.O (G4.pt c)) = eD at heD ⊢
  have hdes : baselineLambda c * desired c T =
      ConvexUnfolding.SectionI.ReliefSelection.nu * (baselineLoad c : Rat) + eta T := by
    unfold desired
    rw [Rat.div_def, Rat.mul_comm, Rat.mul_assoc, Rat.inv_mul_cancel _ (Rat.ne_of_gt hl), Rat.mul_one]
  -- `R²/f ≤ desired`
  have hq : R * R / baselineFactor c ≤ desired c T := by
    have hfi : 0 < (baselineFactor c)⁻¹ := Rat.inv_pos.mpr hf
    have := Rat.mul_le_mul_of_nonneg_right hR (Rat.le_of_lt hfi)
    have e1 : baselineFactor c * desired c T * (baselineFactor c)⁻¹ = desired c T := by
      rw [Rat.mul_comm (baselineFactor c), Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hf), Rat.mul_one]
    rw [Rat.div_def]; grind
  have h1 := Rat.mul_le_mul_of_nonneg_left hq (Rat.le_of_lt hl)
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt heD)
  rw [hdes] at h2
  grind

end ConvexUnfolding.SectionI.Fib.SBase
