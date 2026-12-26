module

public import ConvexUnfolding.Nets.PropW.Statement

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, G2b/G2c: the baseline window and the Lemma 5 box certificate

Module `ConvexUnfolding.Nets.PropW.BoxCert`, namespace `ConvexUnfolding.SectionI.PropW`.

Proved:

* **`boxPoint_window`**: for every target `T ≥ 1` and
  `i < 3`, the box coordinate `boxCoord i T` of S's relief rule (the box point `Con.boxPoint`) satisfies
  `BaselineOK T i`: `ν τ_i + η − η/2^60 < λ_i r_i²/c_i ≤ ν τ_i + η` with `r_i = boxCoord i T/2^350`
  (from S's `baseline_assertion` and the inherited `floorSqrt_bounds`);
* `row_decomp`: on the window, a row polynomial equals `K + η β + η² Cq` with `β ≥ bLo` (and `≤ bHi`);
* **`row_lower : RowLowerStatement`** (Lemma 5, first alternative): `0 ≤ K`, `0 < mLo` ⇒ `row ≥ η·mLo`;
* `row_upper` (second alternative): `K ≤ 0`, `0 < mHi` ⇒ `row ≤ −η·mHi`;
* `row_pure`: `c = q_i = kw = 0` ⇒ `row = q3/T²`;
* **`rowCert_sound`**: `rowCertOK R = true` ⇒ `row ≥ μ/T²`, `μ = 2^-1997`, on the whole window (every `T ≥ 1`,
  every window point, every admissible source curvature `W`); `rowCert_sound_actual`: the same at S's actual
  box point `Con.boxPoint N T`.

Here a row polynomial is written in the Lean box variables `(t0,t1,t2,t3 = 1/T)` and the source curvature
`W`; Lemma 5's argument is simplified: `K ≥ 0`, `η ≤ ηmax` give `K ≥ η K/ηmax` directly.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.ReliefSelection

theorem div_pos' (a b : Rat) (ha : 0<a) (hb : 0<b) : 0<a/b := by
  rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem div_nonneg' (a b : Rat) (ha : 0≤a) (hb : 0<b) : 0≤a/b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem nu_pos : 0<nu := by unfold nu; exact div_pos' _ _ (by decide) (power_pos 600)

theorem eta_pos (T : Nat) (hT : 1≤T) : 0<eta T := by
  unfold eta
  have : (0:Rat)<64*(T:Rat) := by
    have : (1:Rat)≤(T:Rat) := by exact_mod_cast hT
    grind
  exact div_pos' _ _ nu_pos this

theorem eta_le_max (T : Nat) (hT : 1≤T) : eta T≤etaMax := by
  have h1 : (1:Rat)≤(T:Rat) := by exact_mod_cast hT
  have hT0 : (T:Rat)≠0 := by grind
  have e : eta T*(T:Rat)=etaMax := by unfold eta etaMax; grind
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (eta_pos T hT))
  grind

theorem factor_pos (i : Nat) : 0<baselineFactor i := by
  rcases i with _ | _ | i
  · decide +kernel
  · decide +kernel
  · show 0<baselineFactor 2; decide +kernel

theorem lambda_pos (i : Nat) : 0<baselineLambda i := by
  rcases i with _ | _ | i
  · decide +kernel
  · decide +kernel
  · show 0<baselineLambda 2; decide +kernel

/-- **G2b** (Lemma 3 item 1): the actual box coordinates lie in the baseline window. -/
theorem boxPoint_window (T i : Nat) (hT : 1≤T) : BaselineOK T i (boxCoord i T) := by
  have hc := factor_pos i
  have hl := lambda_pos i
  have ha := baseline_assertion i T hT
  have hr : boxCoord i T/power 350=baselineRelief i T := by
    unfold boxCoord; have := power_ne_zero 350; grind
  unfold BaselineOK
  rw [hr]
  have hdes : baselineLambda i*desired i T=nu*(baselineLoad i:Rat)+eta T := by
    unfold desired; have : baselineLambda i≠0 := by grind
    grind
  have hq0 : 0≤baselineFactor i*desired i T := by
    have : 0≤desired i T := by
      unfold desired eta
      have h1 : 0≤nu*(baselineLoad i:Rat) := Rat.mul_nonneg (Rat.le_of_lt nu_pos) (by exact_mod_cast Nat.zero_le _)
      have h2 := Rat.le_of_lt (eta_pos T hT)
      unfold eta at h2
      exact div_nonneg' _ _ (by grind) hl
    exact Rat.mul_nonneg (Rat.le_of_lt hc) this
  have hb := (ConvexUnfolding.SectionC.SourceRounding.floorSqrt_bounds _ (baselinePrecision T) hq0).2.1
  have hbr : baselineRelief i T*baselineRelief i T≤baselineFactor i*desired i T := hb
  generalize baselineRelief i T = r at hbr ha ⊢
  have hcne : baselineFactor i≠0 := by grind
  have e1 : baselineLambda i*(desired i T-r*r/baselineFactor i)=
      (nu*(baselineLoad i:Rat)+eta T)-baselineLambda i*(r*r/baselineFactor i) := by grind
  rw [e1] at ha
  refine ⟨by grind, ?_⟩
  have h2 : r*r/baselineFactor i≤desired i T := by
    have := Rat.mul_le_mul_of_nonneg_right hbr (Rat.le_of_lt (Rat.inv_pos.mpr hc))
    have e : r*r/baselineFactor i=r*r*(baselineFactor i)⁻¹ := Rat.div_def _ _
    have e' : baselineFactor i*desired i T*(baselineFactor i)⁻¹=desired i T := by grind
    grind
  have := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt hl)
  grind

/-! ### The decomposition `row = K + η β + η² Cq` -/

theorem loB_le (b x η : Rat) (hη : 0≤η) (h1 : η-η/power 60≤x) (h2 : x≤η) : η*loB b≤b*x := by
  unfold loB
  have hp : (0:Rat)<power 60 := power_pos 60
  have e : η*(b*(1-1/power 60))=b*(η-η/power 60) := by grind
  rcases (Rat.le_total : 0≤b ∨ b≤0) with hb | hb
  · have hm : η*min b (b*(1-1/power 60))≤η*(b*(1-1/power 60)) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) hη
    have := Rat.mul_le_mul_of_nonneg_left h1 hb
    grind
  · have hm : η*min b (b*(1-1/power 60))≤η*b := Rat.mul_le_mul_of_nonneg_left (by grind) hη
    have := Rat.mul_le_mul_of_nonneg_left h2 (show 0≤-b by grind)
    grind

theorem hiB_ge (b x η : Rat) (hη : 0≤η) (h1 : η-η/power 60≤x) (h2 : x≤η) : b*x≤η*hiB b := by
  unfold hiB
  have e : η*(b*(1-1/power 60))=b*(η-η/power 60) := by grind
  rcases (Rat.le_total : 0≤b ∨ b≤0) with hb | hb
  · have hm : η*b≤η*max b (b*(1-1/power 60)) := Rat.mul_le_mul_of_nonneg_left (by grind) hη
    have := Rat.mul_le_mul_of_nonneg_left h2 hb
    grind
  · have hm : η*(b*(1-1/power 60))≤η*max b (b*(1-1/power 60)) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) hη
    have := Rat.mul_le_mul_of_nonneg_left h1 (show 0≤-b by grind)
    grind

theorem kw_lo (kw Wv η : Rat) (hη : 0≤η) (h1 : 3*nu-(256/1000000)*η≤Wv) (h2 : Wv≤3*nu) :
    η*min 0 (-(kw*(256/1000000)))≤kw*Wv-3*nu*kw := by
  rcases (Rat.le_total : 0≤kw ∨ kw≤0) with hk | hk
  · have hm : η*min 0 (-(kw*(256/1000000)))≤η*(-(kw*(256/1000000))) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) hη
    have := Rat.mul_le_mul_of_nonneg_left h1 hk
    grind
  · have hm : η*min 0 (-(kw*(256/1000000)))≤η*0 := Rat.mul_le_mul_of_nonneg_left (by grind) hη
    have := Rat.mul_le_mul_of_nonneg_left h2 (show 0≤-kw by grind)
    grind

theorem kw_hi (kw Wv η : Rat) (hη : 0≤η) (h1 : 3*nu-(256/1000000)*η≤Wv) (h2 : Wv≤3*nu) :
    kw*Wv-3*nu*kw≤η*max 0 (-(kw*(256/1000000))) := by
  rcases (Rat.le_total : 0≤kw ∨ kw≤0) with hk | hk
  · have hm : η*0≤η*max 0 (-(kw*(256/1000000))) := Rat.mul_le_mul_of_nonneg_left (by grind) hη
    have := Rat.mul_le_mul_of_nonneg_left h2 hk
    grind
  · have hm : η*(-(kw*(256/1000000)))≤η*max 0 (-(kw*(256/1000000))) :=
      Rat.mul_le_mul_of_nonneg_left (by grind) hη
    have := Rat.mul_le_mul_of_nonneg_left h1 (show 0≤-kw by grind)
    grind

/-- `q t² = b·L` with `L = λ (t/2^350)²/c` the windowed quantity. -/
theorem q_split (q t : Rat) (i : Nat) :
    q*(t*t)=bCoef q i*(baselineLambda i*(t/power 350*(t/power 350)/baselineFactor i)) := by
  unfold bCoef
  have hc : baselineFactor i≠0 := by have := factor_pos i; grind
  have hl : baselineLambda i≠0 := by have := lambda_pos i; grind
  have hp : power 700=power 350*power 350 := power_add 350 350
  have hp0 : power 350≠0 := power_ne_zero 350
  rw [hp]
  grind

/-- `q3/T² = Cq η²`. -/
theorem t3_split (q3 : Rat) (T : Nat) (hT : 1≤T) :
    q3*(1/(T:Rat)*(1/(T:Rat)))=q3*power 1212*(eta T*eta T) := by
  have h1 : (1:Rat)≤(T:Rat) := by exact_mod_cast hT
  have hT0 : (T:Rat)≠0 := by grind
  have hp : power 1212=power 600*power 600*power 12 := by rw [← power_add, ← power_add]
  have h12 : power 12=4096 := by decide
  have hp0 : power 600≠0 := power_ne_zero 600
  unfold eta nu
  rw [hp, h12]
  grind

theorem row_split (R : RowPoly) (T : Nat) (hT : 1≤T) (t0 t1 t2 Wv : Rat) :
    R.eval t0 t1 t2 (1/(T:Rat)) Wv=R.K+
      (R.b0*(baselineLambda 0*(t0/power 350*(t0/power 350)/baselineFactor 0))-nu*1*R.b0)+
      (R.b1*(baselineLambda 1*(t1/power 350*(t1/power 350)/baselineFactor 1))-nu*2*R.b1)+
      (R.b2*(baselineLambda 2*(t2/power 350*(t2/power 350)/baselineFactor 2))-nu*0*R.b2)+
      (R.kw*Wv-3*nu*R.kw)+R.Cq*(eta T*eta T) := by
  unfold RowPoly.eval RowPoly.K RowPoly.Cq RowPoly.b0 RowPoly.b1 RowPoly.b2
  rw [q_split R.q0 t0 0, q_split R.q1 t1 1, q_split R.q2 t2 2, t3_split R.q3 T hT]
  grind

theorem window_bounds (T i : Nat) (t : Rat) (h : BaselineOK T i t) :
    eta T-eta T/power 60≤baselineLambda i*(t/power 350*(t/power 350)/baselineFactor i)-nu*(baselineLoad i:Rat) ∧
    baselineLambda i*(t/power 350*(t/power 350)/baselineFactor i)-nu*(baselineLoad i:Rat)≤eta T := by
  obtain ⟨h1,h2⟩ := h
  constructor <;> grind

/-- **G2c** (Lemma 5, lower alternative). -/
theorem row_lower : RowLowerStatement := by
  intro R T t0 t1 t2 Wv hT w0 w1 w2 hW hK hm
  have hη := eta_pos T hT
  have hηm := eta_le_max T hT
  have hmax : 0<etaMax := by unfold etaMax; exact div_pos' _ _ nu_pos (by decide)
  rw [row_split R T hT t0 t1 t2 Wv]
  obtain ⟨a0,a0'⟩ := window_bounds T 0 t0 w0
  obtain ⟨a1,a1'⟩ := window_bounds T 1 t1 w1
  obtain ⟨a2,a2'⟩ := window_bounds T 2 t2 w2
  have l0 := loB_le R.b0 _ _ (Rat.le_of_lt hη) a0 a0'
  have l1 := loB_le R.b1 _ _ (Rat.le_of_lt hη) a1 a1'
  have l2 := loB_le R.b2 _ _ (Rat.le_of_lt hη) a2 a2'
  have lw := kw_lo R.kw Wv _ (Rat.le_of_lt hη) hW.1 hW.2
  -- η² Cq ≥ η ηmax min(0,Cq)
  have hC : eta T*(etaMax*min 0 R.Cq)≤R.Cq*(eta T*eta T) := by
    have m1 : min 0 R.Cq≤0 := by grind
    have m2 : min 0 R.Cq≤R.Cq := by grind
    have := Rat.mul_le_mul_of_nonneg_left hηm (show 0≤-(eta T*min 0 R.Cq) by
      have := Rat.mul_le_mul_of_nonneg_left m1 (Rat.le_of_lt hη); grind)
    have := Rat.mul_le_mul_of_nonneg_left m2 (Rat.mul_nonneg (Rat.le_of_lt hη) (Rat.le_of_lt hη))
    grind
  -- K ≥ η K/ηmax
  have hKK : eta T*(R.K/etaMax)≤R.K := by
    have e : eta T*(R.K/etaMax)=R.K*(eta T/etaMax) := by grind
    rw [e]
    have hle : eta T/etaMax≤1 := by
      have hi : etaMax*etaMax⁻¹=1 := Rat.mul_inv_cancel _ (by grind)
      have := Rat.mul_le_mul_of_nonneg_right hηm (Rat.le_of_lt (Rat.inv_pos.mpr hmax))
      rw [Rat.div_def]; grind
    have := Rat.mul_le_mul_of_nonneg_left hle hK
    grind
  unfold RowPoly.mLo RowPoly.bLo
  have c0 : ((baselineLoad 0:Nat):Rat)=1 := by unfold baselineLoad; grind
  have c1 : ((baselineLoad 1:Nat):Rat)=2 := by unfold baselineLoad; grind
  have c2 : ((baselineLoad 2:Nat):Rat)=0 := by unfold baselineLoad; grind
  rw [c0] at l0
  rw [c1] at l1
  rw [c2] at l2
  generalize baselineLambda 0*(t0/power 350*(t0/power 350)/baselineFactor 0) = L0 at l0 ⊢
  generalize baselineLambda 1*(t1/power 350*(t1/power 350)/baselineFactor 1) = L1 at l1 ⊢
  generalize baselineLambda 2*(t2/power 350*(t2/power 350)/baselineFactor 2) = L2 at l2 ⊢
  clear a0 a0' a1 a1' a2 a2' w0 w1 w2
  grind

/-- Lemma 5, upper alternative. -/
theorem row_upper (R : RowPoly) (T : Nat) (t0 t1 t2 Wv : Rat) (hT : 1≤T) (w0 : BaselineOK T 0 t0)
    (w1 : BaselineOK T 1 t1) (w2 : BaselineOK T 2 t2) (hW : WWindow T Wv) (hK : R.K≤0) :
    R.eval t0 t1 t2 (1/(T:Rat)) Wv≤-(eta T*R.mHi) := by
  have hη := eta_pos T hT
  have hηm := eta_le_max T hT
  have hmax : 0<etaMax := by unfold etaMax; exact div_pos' _ _ nu_pos (by decide)
  rw [row_split R T hT t0 t1 t2 Wv]
  obtain ⟨a0,a0'⟩ := window_bounds T 0 t0 w0
  obtain ⟨a1,a1'⟩ := window_bounds T 1 t1 w1
  obtain ⟨a2,a2'⟩ := window_bounds T 2 t2 w2
  have l0 := hiB_ge R.b0 _ _ (Rat.le_of_lt hη) a0 a0'
  have l1 := hiB_ge R.b1 _ _ (Rat.le_of_lt hη) a1 a1'
  have l2 := hiB_ge R.b2 _ _ (Rat.le_of_lt hη) a2 a2'
  have lw := kw_hi R.kw Wv _ (Rat.le_of_lt hη) hW.1 hW.2
  have hC : R.Cq*(eta T*eta T)≤eta T*(etaMax*max 0 R.Cq) := by
    have m1 : 0≤max 0 R.Cq := by grind
    have m2 : R.Cq≤max 0 R.Cq := by grind
    have := Rat.mul_le_mul_of_nonneg_left hηm (Rat.mul_nonneg (Rat.le_of_lt hη) m1)
    have := Rat.mul_le_mul_of_nonneg_left m2 (Rat.mul_nonneg (Rat.le_of_lt hη) (Rat.le_of_lt hη))
    grind
  have hKK : R.K≤eta T*(R.K/etaMax) := by
    have e : eta T*(R.K/etaMax)=R.K*(eta T/etaMax) := by grind
    rw [e]
    have hle : eta T/etaMax≤1 := by
      have hi : etaMax*etaMax⁻¹=1 := Rat.mul_inv_cancel _ (by grind)
      have := Rat.mul_le_mul_of_nonneg_right hηm (Rat.le_of_lt (Rat.inv_pos.mpr hmax))
      rw [Rat.div_def]; grind
    have := Rat.mul_le_mul_of_nonneg_left hle (show 0≤-R.K by grind)
    grind
  unfold RowPoly.mHi RowPoly.bHi
  have c0 : ((baselineLoad 0:Nat):Rat)=1 := by unfold baselineLoad; grind
  have c1 : ((baselineLoad 1:Nat):Rat)=2 := by unfold baselineLoad; grind
  have c2 : ((baselineLoad 2:Nat):Rat)=0 := by unfold baselineLoad; grind
  rw [c0] at l0
  rw [c1] at l1
  rw [c2] at l2
  generalize baselineLambda 0*(t0/power 350*(t0/power 350)/baselineFactor 0) = L0 at l0 ⊢
  generalize baselineLambda 1*(t1/power 350*(t1/power 350)/baselineFactor 1) = L1 at l1 ⊢
  generalize baselineLambda 2*(t2/power 350*(t2/power 350)/baselineFactor 2) = L2 at l2 ⊢
  clear a0 a0' a1 a1' a2 a2' w0 w1 w2
  grind

/-- A pure `t3²` row. -/
theorem row_pure (R : RowPoly) (T : Nat) (t0 t1 t2 Wv : Rat) (hc : R.c=0) (h0 : R.q0=0) (h1 : R.q1=0)
    (h2 : R.q2=0) (hw : R.kw=0) : R.eval t0 t1 t2 (1/(T:Rat)) Wv=R.q3*(1/(T:Rat)*(1/(T:Rat))) := by
  unfold RowPoly.eval; rw [hc, h0, h1, h2, hw]; grind

/-- **The kernel certificate gives `row ≥ μ/T²`** on the whole window. -/
theorem rowCert_sound (R : RowPoly) (hR : rowCertOK R=true) (T : Nat) (t0 t1 t2 Wv : Rat) (hT : 1≤T)
    (w0 : BaselineOK T 0 t0) (w1 : BaselineOK T 1 t1) (w2 : BaselineOK T 2 t2) (hW : WWindow T Wv) :
    muC*(1/(T:Rat)*(1/(T:Rat)))≤R.eval t0 t1 t2 (1/(T:Rat)) Wv := by
  have h1 : (1:Rat)≤(T:Rat) := by exact_mod_cast hT
  have hT0 : (T:Rat)≠0 := by grind
  have hiT : 0<1/(T:Rat) := div_pos' _ _ (by decide) (by grind)
  have hiT1 : 1/(T:Rat)≤1 := by
    have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt hiT); grind
  have hmu : 0≤muC := by unfold muC; exact div_nonneg' _ _ (by decide) (power_pos 1997)
  unfold rowCertOK at hR
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hR
  rcases hR with ⟨hK, hm⟩ | ⟨⟨⟨⟨⟨hc, h0⟩, h1'⟩, h2⟩, hw⟩, hq⟩
  · have hpos : 0<R.mLo := by have := div_pos' 1 (power 1391) (by decide) (power_pos 1391); grind
    have hl := row_lower R T t0 t1 t2 Wv hT w0 w1 w2 hW hK hpos
    -- η·2^-1391 = μ/T ≥ μ/T²
    have he : eta T*(1/power 1391)=muC*(1/(T:Rat)) := by
      unfold eta nu muC
      have hp : power 1997=power 600*power 6*power 1391 := by rw [← power_add, ← power_add]
      have h6 : power 6=64 := by decide
      rw [hp, h6]
      have := power_ne_zero 600; have := power_ne_zero 1391
      grind
    have s1 := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt (eta_pos T hT))
    have s2 := Rat.mul_le_mul_of_nonneg_left hiT1 (Rat.mul_nonneg hmu (Rat.le_of_lt hiT))
    grind
  · rw [row_pure R T t0 t1 t2 Wv hc h0 h1' h2 hw]
    exact Rat.mul_le_mul_of_nonneg_right hq (Rat.mul_nonneg (Rat.le_of_lt hiT) (Rat.le_of_lt hiT))

/-- `rowCert_sound` at S's actual box point and every admissible source curvature. -/
theorem rowCert_sound_actual (R : RowPoly) (hR : rowCertOK R=true) (N T : Nat) (hT : 1≤T) (Wv : Rat)
    (hW : WWindow T Wv) :
    muC*(1/(T:Rat)*(1/(T:Rat)))≤
      R.eval (Con.boxPoint N T).1 (Con.boxPoint N T).2.1 (Con.boxPoint N T).2.2.1 (1/(T:Rat)) Wv :=
  rowCert_sound R hR T _ _ _ Wv hT (boxPoint_window T 0 hT) (boxPoint_window T 1 hT) (boxPoint_window T 2 hT) hW

/-- The checker is kernel-decidable (a sample `ρ_U²C` row with `C = 2^-460`, i.e. `q3 = 2^-1996`). -/
theorem rowCertOK_sample : rowCertOK ⟨0,0,0,0,1/power 1996,0⟩=true := by decide +kernel

end ConvexUnfolding.SectionI.PropW
