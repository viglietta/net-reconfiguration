module

public import ConvexUnfolding.Nets.PropW.FieldRun

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, G2: Lemma 7 (relief perturbation) for the Lean first-order field

Module `ConvexUnfolding.Nets.PropW.Perturb`, namespace `ConvexUnfolding.SectionI.PropW.Rows`.

* **`firstRatio_lip`** (per face): with `|u_i|, |v_i|, |a|, |b|, |a'|, |b'| ≤ P`, `1 ≤ P`, `1 ≤ psq u`,
  `1 ≤ |D| ≤ 2P²`: `n1 (firstRatio u v a' b' D − firstRatio u v a b D) ≤ 26 P⁵ (|a'−a| + |b'−b|)`
  (integer layout coordinates make `psq u` and `|D|` nonzero integers, so `≥ 1`);
* **`fieldRun_bound`**: if every step has `n1 z₁ ≤ e`, `n1 u ≤ Pu`, `n1 z ≤ Z`, then after `n` steps from the
  zero field every value has `n1 ≤ n (1+2Z)^n e Pu`;
* `compRow_bound`, `rowVal_bound`: a row of a field bounded by `M` is at most `2M (n1 E + n1 w)`;
* **`fieldAt_perturb`**: the field at heights `H'` is the field at `H` plus the run of the first-ratio
  differences (`fieldRun_add`), whence `row_perturb`: `|row(H') − row(H)| ≤ 2 (n(1+2Z)^n e Pu)(n1 E + n1 w)`.

The weight of the active-guard profile in the heights is `(t3/2^768)·ε·d` with `0 ≤ d ≤ 7` (W3's
`refPoint_fixed`, `vtab_dm_le`), `ε = reliefEpsilon N T ≤ 2^-100000`.
-/

@[expose] public section

noncomputable section

namespace ConvexUnfolding.SectionI.PropW.Rows

open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity

theorem abs_le_of_le' (x X : Rat) (h : x.abs ≤ X) : 0 ≤ X := Rat.le_trans (abs_nonneg' x) h

theorem inv_le_one_of (x : Rat) (hx : 1 ≤ x) : 0 ≤ x⁻¹ ∧ x⁻¹ ≤ 1 := by
  have hx0 : x ≠ 0 := by intro h; rw [h] at hx; exact absurd hx (by decide)
  have hi := Rat.mul_inv_cancel x hx0
  have hp := inv_pos_of x x⁻¹ (by grind) hi
  refine ⟨Rat.le_of_lt hp, ?_⟩
  have := Rat.mul_le_mul_of_nonneg_right hx (Rat.le_of_lt hp)
  grind

theorem abs_mul_inv_le (X y M : Rat) (hX : X.abs ≤ M) (hy : 1 ≤ y) : (X*y⁻¹).abs ≤ M := by
  have ⟨h0, h1⟩ := inv_le_one_of y hy
  have h := abs_mul_le_of X y⁻¹ M 1 hX (by rw [Rat.abs_of_nonneg h0]; exact h1)
  grind

/-- Lemma 7 per face: the first ratio is Lipschitz in the two height increments. -/
theorem firstRatio_lip (u v : Point Rat) (a b a' b' D P : Rat) (hP : 1 ≤ P)
    (hu1 : u.1.abs ≤ P) (hu2 : u.2.abs ≤ P) (hv1 : v.1.abs ≤ P) (hv2 : v.2.abs ≤ P)
    (ha : a.abs ≤ P) (hb : b.abs ≤ P) (ha' : a'.abs ≤ P) (hb' : b'.abs ≤ P)
    (hs : 1 ≤ psq u) (hD1 : 1 ≤ D.abs) (hD2 : D.abs ≤ 2*(P*P)) :
    n1 (sub (firstRatio u v a' b' D) (firstRatio u v a b D)) ≤ 26*(P*P*P*P*P)*((a'-a).abs+(b'-b).abs) := by
  have hP0 : 0 ≤ P := by grind
  have hPP : 0 ≤ P*P := Rat.mul_nonneg hP0 hP0
  have hP1 : P ≤ P*P := by have := Rat.mul_le_mul_of_nonneg_left hP hP0; grind
  have hP3 : P*P*P ≤ P*P*P*P*P := by
    have h1 : P*P*P*1 ≤ P*P*P*(P*P) := Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.mul_nonneg hPP hP0)
    grind
  generalize hea : (a'-a).abs = ex
  generalize heb : (b'-b).abs = ey
  have hex : 0 ≤ ex := by rw [← hea]; exact abs_nonneg' _
  have hey : 0 ≤ ey := by rw [← heb]; exact abs_nonneg' _
  -- size of psq u and pdot u v
  have hsP : (psq u).abs ≤ 2*(P*P) := by
    rw [psq_eq]
    have h1 := abs_mul_le_of u.1 u.1 P P hu1 hu1
    have h2 := abs_mul_le_of u.2 u.2 P P hu2 hu2
    have := abs_add_le (u.1*u.1) (u.2*u.2); grind
  have hdP : (pdot u v).abs ≤ 2*(P*P) := by
    rw [pdot_eq]
    have h1 := abs_mul_le_of u.1 v.1 P P hu1 hv1
    have h2 := abs_mul_le_of u.2 v.2 P P hu2 hv2
    have := abs_add_le (u.1*v.1) (u.2*v.2); grind
  -- elementary differences
  have dab : (a'*b'-a*b).abs ≤ P*(ex+ey) := by
    have e : a'*b'-a*b = a'*(b'-b)+b*(a'-a) := by grind
    rw [e]
    have h1 := abs_mul_le_of a' (b'-b) P ey ha' (by rw [heb]; exact Rat.le_refl)
    have h2 := abs_mul_le_of b (a'-a) P ex hb (by rw [hea]; exact Rat.le_refl)
    have := abs_add_le (a'*(b'-b)) (b*(a'-a)); grind
  have daa : (a'*a'-a*a).abs ≤ 2*P*ex := by
    have e : a'*a'-a*a = (a'+a)*(a'-a) := by grind
    rw [e]
    have h1 : (a'+a).abs ≤ 2*P := by have := abs_add_le a' a; grind
    have := abs_mul_le_of (a'+a) (a'-a) (2*P) ex h1 (by rw [hea]; exact Rat.le_refl); grind
  -- the real part
  have hss : 1 ≤ psq u*psq u := by have := Rat.mul_le_mul_of_nonneg_left hs (show 0 ≤ psq u by grind); grind
  have re_e : (sub (firstRatio u v a' b' D) (firstRatio u v a b D)).1 =
      ((a'*b'-a*b)*psq u-pdot u v*(a'*a'-a*a))*(psq u*psq u)⁻¹ := by
    rw [sub_fst', firstRatio_eq, firstRatio_eq]; simp only [Rat.div_def]; grind
  have re_b : (sub (firstRatio u v a' b' D) (firstRatio u v a b D)).1.abs ≤ 6*(P*P*P)*(ex+ey) := by
    rw [re_e]; apply abs_mul_inv_le _ _ _ _ hss
    have h1 := abs_mul_le_of (a'*b'-a*b) (psq u) (P*(ex+ey)) (2*(P*P)) dab hsP
    have h2 := abs_mul_le_of (pdot u v) (a'*a'-a*a) (2*(P*P)) (2*P*ex) hdP daa
    have := abs_sub_le ((a'*b'-a*b)*psq u) (pdot u v*(a'*a'-a*a))
    have h3 : 2*(P*P)*(2*P*ex) ≤ 4*(P*P*P)*(ex+ey) := by
      have := Rat.mul_le_mul_of_nonneg_left (show ex ≤ ex+ey by grind) (show 0 ≤ 4*(P*P*P) by
        have := Rat.mul_nonneg hPP hP0; grind)
      grind
    grind
  -- the imaginary part
  have dX1 : ((a'*v.1-b'*u.1)-(a*v.1-b*u.1)).abs ≤ P*(ex+ey) := by
    have e : (a'*v.1-b'*u.1)-(a*v.1-b*u.1) = (a'-a)*v.1-(b'-b)*u.1 := by grind
    rw [e]
    have h1 := abs_mul_le_of (a'-a) v.1 ex P (by rw [hea]; exact Rat.le_refl) hv1
    have h2 := abs_mul_le_of (b'-b) u.1 ey P (by rw [heb]; exact Rat.le_refl) hu1
    have := abs_sub_le ((a'-a)*v.1) ((b'-b)*u.1); grind
  have dX2 : ((a'*v.2-b'*u.2)-(a*v.2-b*u.2)).abs ≤ P*(ex+ey) := by
    have e : (a'*v.2-b'*u.2)-(a*v.2-b*u.2) = (a'-a)*v.2-(b'-b)*u.2 := by grind
    rw [e]
    have h1 := abs_mul_le_of (a'-a) v.2 ex P (by rw [hea]; exact Rat.le_refl) hv2
    have h2 := abs_mul_le_of (b'-b) u.2 ey P (by rw [heb]; exact Rat.le_refl) hu2
    have := abs_sub_le ((a'-a)*v.2) ((b'-b)*u.2); grind
  have pX1 : ((a'*v.1-b'*u.1)+(a*v.1-b*u.1)).abs ≤ 4*(P*P) := by
    have h1 := abs_mul_le_of a' v.1 P P ha' hv1; have h2 := abs_mul_le_of b' u.1 P P hb' hu1
    have h3 := abs_mul_le_of a v.1 P P ha hv1; have h4 := abs_mul_le_of b u.1 P P hb hu1
    have := abs_add_le (a'*v.1-b'*u.1) (a*v.1-b*u.1)
    have := abs_sub_le (a'*v.1) (b'*u.1); have := abs_sub_le (a*v.1) (b*u.1); grind
  have pX2 : ((a'*v.2-b'*u.2)+(a*v.2-b*u.2)).abs ≤ 4*(P*P) := by
    have h1 := abs_mul_le_of a' v.2 P P ha' hv2; have h2 := abs_mul_le_of b' u.2 P P hb' hu2
    have h3 := abs_mul_le_of a v.2 P P ha hv2; have h4 := abs_mul_le_of b u.2 P P hb hu2
    have := abs_add_le (a'*v.2-b'*u.2) (a*v.2-b*u.2)
    have := abs_sub_le (a'*v.2) (b'*u.2); have := abs_sub_le (a*v.2) (b*u.2); grind
  have dcq : (crossQ u v a' b'-crossQ u v a b).abs ≤ 8*(P*P*P)*(ex+ey) := by
    have e : crossQ u v a' b'-crossQ u v a b =
        ((a'*v.1-b'*u.1)-(a*v.1-b*u.1))*((a'*v.1-b'*u.1)+(a*v.1-b*u.1))+
        ((a'*v.2-b'*u.2)-(a*v.2-b*u.2))*((a'*v.2-b'*u.2)+(a*v.2-b*u.2)) := by
      rw [crossQ_def, crossQ_def]; grind
    rw [e]
    have h1 := abs_mul_le_of _ _ _ _ dX1 pX1
    have h2 := abs_mul_le_of _ _ _ _ dX2 pX2
    have := abs_add_le (((a'*v.1-b'*u.1)-(a*v.1-b*u.1))*((a'*v.1-b'*u.1)+(a*v.1-b*u.1)))
      (((a'*v.2-b'*u.2)-(a*v.2-b*u.2))*((a'*v.2-b'*u.2)+(a*v.2-b*u.2)))
    grind
  have hD0 : D ≠ 0 := by intro h; rw [h] at hD1; exact absurd hD1 (by decide)
  have hDi : (2*D)⁻¹.abs ≤ 1 := by
    rcases (Rat.le_total : (0:Rat) ≤ D ∨ D ≤ 0) with h|h
    · rw [Rat.abs_of_nonneg h] at hD1
      have ⟨i0, i1⟩ := inv_le_one_of (2*D) (by grind)
      rw [Rat.abs_of_nonneg i0]; exact i1
    · rw [Rat.abs_of_nonpos h] at hD1
      have ⟨i0, i1⟩ := inv_le_one_of (-(2*D)) (by grind)
      have m1 := Rat.mul_inv_cancel (2*D) (by grind)
      have m2 := Rat.mul_inv_cancel (-(2*D)) (by grind)
      have e : (2*D)⁻¹ = -(-(2*D))⁻¹ := by
        have : (2*D)⁻¹ = (2*D)⁻¹*((-(2*D))*(-(2*D))⁻¹) := by rw [m2]; grind
        grind
      rw [e, abs_neg', Rat.abs_of_nonneg i0]; exact i1
  have im_e : (sub (firstRatio u v a' b' D) (firstRatio u v a b D)).2 =
      ((crossQ u v a' b'-crossQ u v a b)*(2*D)⁻¹*psq u-D*(a'*a'-a*a))*(psq u*psq u)⁻¹ := by
    rw [sub_snd', firstRatio_eq, firstRatio_eq]; simp only [Rat.div_def]; grind
  have im_b : (sub (firstRatio u v a' b' D) (firstRatio u v a b D)).2.abs ≤ 20*(P*P*P*P*P)*(ex+ey) := by
    rw [im_e]; apply abs_mul_inv_le _ _ _ _ hss
    have h1 := abs_mul_le_of _ _ _ _ dcq hDi
    have h2 := abs_mul_le_of _ _ _ _ h1 hsP
    have h3 := abs_mul_le_of D (a'*a'-a*a) (2*(P*P)) (2*P*ex) hD2 daa
    have := abs_sub_le ((crossQ u v a' b'-crossQ u v a b)*(2*D)⁻¹*psq u) (D*(a'*a'-a*a))
    have k1 : 8*(P*P*P)*(ex+ey)*1*(2*(P*P)) = 16*(P*P*P*P*P)*(ex+ey) := by grind
    have k2 : 2*(P*P)*(2*P*ex) ≤ 4*(P*P*P*P*P)*(ex+ey) := by
      have := Rat.mul_le_mul_of_nonneg_left hP3 (show 0 ≤ 4*ex by grind)
      have := Rat.mul_le_mul_of_nonneg_left (show ex ≤ ex+ey by grind)
        (show 0 ≤ 4*(P*P*P*P*P) by have := Rat.mul_nonneg (Rat.mul_nonneg hPP hPP) hP0; grind)
      grind
    grind
  unfold n1
  have := Rat.mul_le_mul_of_nonneg_left hP3 (show 0 ≤ 6*(ex+ey) by grind)
  grind

/-! ## Propagation through the run -/

/-- Every value of the field has `n1 ≤ M`. -/
def NB (U : Nat → Nat → Point Rat) (M : Rat) : Prop := ∀ h k, n1 (U h k) ≤ M

theorem n1_zero_pt : n1 ((0:Rat),(0:Rat)) = 0 := n1_zero

theorem cast_zero' : ((0:Nat):Rat) = 0 := rfl
theorem cast_succ' (n : Nat) : ((n+1 : Nat) : Rat) = (n:Rat)+1 := by rw [Rat.natCast_add]; rfl

theorem one_le_pow' (K : Rat) (hK : 1 ≤ K) : ∀ n : Nat, 1 ≤ K^n
  | 0 => by rw [Rat.pow_zero]; exact Rat.le_refl
  | n+1 => by
    rw [Rat.pow_succ]
    have ih := one_le_pow' K hK n
    have := Rat.mul_le_mul_of_nonneg_left hK (show 0 ≤ K^n by grind)
    grind

theorem NB_mono (U : Nat → Nat → Point Rat) (M M' : Rat) (h : NB U M) (hM : M ≤ M') : NB U M' :=
  fun h' k => Rat.le_trans (h h' k) hM

theorem n1_fstep_le (z z1 u Ua Ub : Point Rat) :
    n1 (fstep z z1 u Ua Ub) ≤ n1 Ua+n1 z1*n1 u+n1 z*(n1 Ub+n1 Ua) := by
  unfold fstep
  have h1 := n1_add_le (add Ua (cmul z1 u)) (cmul z (sub Ub Ua))
  have h2 := n1_add_le Ua (cmul z1 u)
  have h3 := n1_cmul_le z1 u
  have h4 := n1_cmul_le z (sub Ub Ua)
  have h5 := n1_sub_le Ub Ua
  have h6 := Rat.mul_le_mul_of_nonneg_left h5 (n1_nonneg z)
  grind

theorem runStep_bound (fc : Nat → Tri3) (zf : Step → Point Rat) (U : Nat → Nat → Point Rat) (s : Step)
    (M e Pu Z : Rat) (hU : NB U M) (hM : 0 ≤ M) (hz1 : n1 (zf s) ≤ e) (hu : n1 (uS fc s) ≤ Pu)
    (hz : n1 (zS0 fc s) ≤ Z) (hZ : 0 ≤ Z) (he : 0 ≤ e) (hPu : 0 ≤ Pu) :
    NB (runStep fc zf U s) ((1+2*Z)*M+e*Pu) := by
  have hep : 0 ≤ e*Pu := Rat.mul_nonneg he hPu
  have hZM : 0 ≤ Z*M := Rat.mul_nonneg hZ hM
  have big : M ≤ (1+2*Z)*M+e*Pu := by grind
  have hA : n1 (hingeA U s) ≤ M := by
    unfold hingeA; split
    · rw [n1_zero_pt]; exact hM
    · exact hU _ _
  have hB : n1 (hingeB U s) ≤ M := by
    unfold hingeB; split
    · rw [n1_zero_pt]; exact hM
    · exact hU _ _
  have hC : n1 (fstep (zS0 fc s) (zf s) (uS fc s) (hingeA U s) (hingeB U s)) ≤ (1+2*Z)*M+e*Pu := by
    have h := n1_fstep_le (zS0 fc s) (zf s) (uS fc s) (hingeA U s) (hingeB U s)
    have k1 := mul_le_mul4 _ _ _ _ (n1_nonneg _) hz1 (n1_nonneg _) hu
    have hnn : 0 ≤ n1 (hingeB U s)+n1 (hingeA U s) := by
      have := n1_nonneg (hingeB U s); have := n1_nonneg (hingeA U s); grind
    have k2 := mul_le_mul4 _ _ _ _ (n1_nonneg _) hz hnn (show n1 (hingeB U s)+n1 (hingeA U s) ≤ M+M by grind)
    grind
  intro h k
  unfold runStep
  split
  · unfold newVals; split
    · exact Rat.le_trans hA big
    · split
      · exact Rat.le_trans hB big
      · exact hC
  · exact Rat.le_trans (hU h k) big

/-- **Propagation bound**: from a field bounded by `M`, after the steps `ss` (each with `n1 z₁ ≤ e`,
`n1 u ≤ Pu`, `n1 z ≤ Z`) every value has `n1 ≤ (1+2Z)^n (M + n e Pu)`, `n = ss.length`. -/
theorem fieldRun_bound (fc : Nat → Tri3) (zf : Step → Point Rat) (e Pu Z : Rat) (hZ : 0 ≤ Z) (he : 0 ≤ e)
    (hPu : 0 ≤ Pu) : ∀ (ss : List Step) (U : Nat → Nat → Point Rat) (M : Rat), 0 ≤ M → NB U M →
      (∀ s ∈ ss, n1 (zf s) ≤ e ∧ n1 (uS fc s) ≤ Pu ∧ n1 (zS0 fc s) ≤ Z) →
      NB (fieldRun fc zf ss U) ((1+2*Z)^ss.length*(M+(ss.length:Rat)*(e*Pu)))
  | [], U, M, _, hU, _ => by
    show NB U _
    exact NB_mono U M _ hU (by simp only [List.length_nil, Rat.pow_zero, cast_zero']; grind)
  | s :: ss, U, M, hM, hU, hs => by
    show NB (fieldRun fc zf ss (runStep fc zf U s)) _
    have ⟨h1, h2, h3⟩ := hs s (List.mem_cons_self ..)
    have hep : 0 ≤ e*Pu := Rat.mul_nonneg he hPu
    have hZM : 0 ≤ Z*M := Rat.mul_nonneg hZ hM
    have hstep := runStep_bound fc zf U s M e Pu Z hU hM h1 h2 h3 hZ he hPu
    have ih := fieldRun_bound fc zf e Pu Z hZ he hPu ss _ ((1+2*Z)*M+e*Pu) (by grind) hstep
      (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    apply NB_mono _ _ _ ih
    have hK : 1 ≤ 1+2*Z := by grind
    have hKn : 1 ≤ (1+2*Z)^ss.length := one_le_pow' _ hK _
    have hn : (0:Rat) ≤ (ss.length:Rat) := by exact_mod_cast Nat.zero_le _
    simp only [List.length_cons, Rat.pow_succ, cast_succ']
    generalize (1+2*Z)^ss.length = Kn at hKn ⊢
    generalize (ss.length:Rat) = n at hn ⊢
    have k1 : 0 ≤ Kn*(1+2*Z)-Kn := by have := Rat.mul_le_mul_of_nonneg_left hK (show 0 ≤ Kn by grind); grind
    have k4 : 0 ≤ (Kn*(1+2*Z)-Kn)*((n+1)*(e*Pu)) :=
      Rat.mul_nonneg k1 (Rat.mul_nonneg (by grind) hep)
    grind

/-! ## Rows of a bounded field, and the perturbation of the heights -/

theorem compRow_bound (E dE w dW : Point Rat) (M : Rat) (hE : n1 dE ≤ M) (hW : n1 dW ≤ M) :
    (compRow E dE w dW).abs ≤ M*(n1 E+n1 w) := by
  unfold compRow
  have h1 : (pdet dE w).abs ≤ n1 dE*n1 w := det_abs_le dE w
  have h2 : (pdet E dW).abs ≤ n1 E*n1 dW := det_abs_le E dW
  have h3 := abs_add_le (pdet dE w) (pdet E dW)
  have k1 := Rat.mul_le_mul_of_nonneg_right hE (n1_nonneg w)
  have k2 := Rat.mul_le_mul_of_nonneg_left hW (n1_nonneg E)
  grind

theorem rowVal_bound (fc : Nat → Tri3) (V : Nat → Nat → Point Rat) (M : Rat) (hV : NB V M)
    (a b i j afb k sg : Nat) :
    (rowVal fc V a b i j afb k sg).abs ≤ (2*M)*(n1 (sub (cpt fc (if afb = 0 then a else b) ((k+1)%3))
      (cpt fc (if afb = 0 then a else b) k))+n1 (sub (cpt fc b j) (cpt fc a i))) := by
  unfold rowVal
  have hb := compRow_bound (sub (cpt fc (if afb = 0 then a else b) ((k+1)%3)) (cpt fc (if afb = 0 then a else b) k))
    (sub (V (if afb = 0 then a else b) ((k+1)%3)) (V (if afb = 0 then a else b) k))
    (sub (cpt fc b j) (cpt fc a i)) (sub (V b j) (V a i)) (2*M)
    (by have := n1_sub_le (V (if afb = 0 then a else b) ((k+1)%3)) (V (if afb = 0 then a else b) k)
        have := hV (if afb = 0 then a else b) ((k+1)%3); have := hV (if afb = 0 then a else b) k; grind)
    (by have := n1_sub_le (V b j) (V a i); have := hV b j; have := hV a i; grind)
  split
  · rw [Rat.one_mul]; exact hb
  · rw [show ∀ x : Rat, (-1:Rat)*x = -x from fun x => by grind, abs_neg']; exact hb

/-- **Height perturbation**: the field at heights `H'` is the field at `H` plus the run of the differences of
the first ratios. -/
theorem fieldAt_perturb (fc : Nat → Tri3) (ss : List Step) (H H' : Nat → Rat) :
    fieldAt fc ss H' = addF (fieldAt fc ss H) (fieldRun fc (fun s => sub (zOf fc H' s) (zOf fc H s)) ss zeroF) := by
  unfold fieldAt
  rw [← lin_run]
  apply fieldRun_congr
  intro s _
  apply Prod.ext <;> simp only [add_fst', add_snd', sub_fst', sub_snd'] <;> grind

/-- **Lemma 7 for a row**: if every step's first ratio moves by `n1 ≤ e` between `H` and `H'`, then the row
moves by at most `2·(1+2Z)^n (n e Pu)·(n1 E + n1 w)`. -/
theorem row_perturb (fc : Nat → Tri3) (ss : List Step) (H H' : Nat → Rat) (e Pu Z : Rat) (hZ : 0 ≤ Z) (he : 0 ≤ e)
    (hPu : 0 ≤ Pu) (hs : ∀ s ∈ ss, n1 (sub (zOf fc H' s) (zOf fc H s)) ≤ e ∧ n1 (uS fc s) ≤ Pu ∧ n1 (zS0 fc s) ≤ Z)
    (a b i j afb k sg : Nat) :
    (rowVal fc (fieldAt fc ss H') a b i j afb k sg-rowVal fc (fieldAt fc ss H) a b i j afb k sg).abs ≤
      (2*((1+2*Z)^ss.length*(0+(ss.length:Rat)*(e*Pu))))*
        (n1 (sub (cpt fc (if afb = 0 then a else b) ((k+1)%3)) (cpt fc (if afb = 0 then a else b) k))+
          n1 (sub (cpt fc b j) (cpt fc a i))) := by
  rw [fieldAt_perturb fc ss H H', rowVal_add]
  have hb := fieldRun_bound fc (fun s => sub (zOf fc H' s) (zOf fc H s)) e Pu Z hZ he hPu ss zeroF 0
    Rat.le_refl (fun _ _ => by unfold zeroF; rw [n1_zero_pt]; exact Rat.le_refl) hs
  have := rowVal_bound fc _ _ hb a b i j afb k sg
  rw [show rowVal fc (fieldAt fc ss H) a b i j afb k sg+rowVal fc (fieldRun fc (fun s => sub (zOf fc H' s)
    (zOf fc H s)) ss zeroF) a b i j afb k sg-rowVal fc (fieldAt fc ss H) a b i j afb k sg =
    rowVal fc (fieldRun fc (fun s => sub (zOf fc H' s) (zOf fc H s)) ss zeroF) a b i j afb k sg by grind]
  exact this

end ConvexUnfolding.SectionI.PropW.Rows
