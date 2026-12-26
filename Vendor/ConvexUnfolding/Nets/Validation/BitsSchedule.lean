module

public import ConvexUnfolding.Nets.Validation.LinkCycles
public import ConvexUnfolding.Nets.Body.SizeBounds

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# (R-bits), (B), (K), and Theorem V reduced to strict supports at the reference

Module `ConvexUnfolding.Nets.Validation.BitsSchedule`.

**What is proved.**
* `bounded_of_ratBits`: a rational with at most `C` bits (`Con.ratBits`) is bounded by `2^C`.
* `orient_integral`, `orient_gap` **(R-bits)**: the orientation of four points, times the
  product of their coordinate denominators, is an integer (homogeneous 4×4 determinant with
  rows scaled by the denominator products). Hence a nonzero orientation of points with `C`-bit
  coordinates is at least `2^-(12C)` in absolute value.
* `schedule_facts`: from the unchanged `FiniteSchedule.squeezePower`, through
  `every_requirement` (determinant and guard rows) and `Con.schedule_k`, the scheduled `k`
  satisfies `A + 100 ≤ 2k` and `296·C_v ≤ k`.
* `schedule_gap` **(K)**: these give `e ≤ 2^{C_v}` and `336·e·(2^{C_v})² < s·2^-(12 C_v)`, with
  `e = 2^A s⁴` and `s = 2^-k`. Note that (B) uses `B = 2^{C_v}`, not the prose box `B = 4`,
  so no coordinate box (R-box) is needed. The margin comes from the guard row
  (`k ≥ 296 C_v`) together with the determinant row, rather than from (K-sup) alone.
* `box_ref` **(B)**; `gap_of_strict`: strict support at the reference gives `GapTri` with
  `δ = 2^-(12 C_v)`; `FL_sorted`: every face of `fullLabels N` has strictly sorted labels
  below `901 + N` (one small kernel check on the base triples).
* `theoremV_of_strict`: `TheoremVSpec (Con.bodyData H)` for every `H`, from the single
  hypothesis that every constructed face is strictly supporting for the reference points
  `refList o` (Proposition V4).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.RationalArea ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.DyadicBounds (power power_pos power_add power_mono)

/-! ## 1. Bit sizes -/

theorem lt_two_pow_bitLength (n : Nat) : n<2^SectionB.FiniteSchedule.bitLength n := by
  unfold SectionB.FiniteSchedule.bitLength
  split
  · subst n; decide
  · exact Nat.lt_log2_self

theorem natCast_two_pow (C : Nat) : ((2^C : Nat) : Rat)=power C := by
  induction C with
  | zero => rfl
  | succ C ih => rw [Nat.pow_succ,Rat.natCast_mul,ih,SectionC.DyadicBounds.power_succ]; rfl

theorem rat_mul_den (q : Rat) : q*(q.den : Rat)=(q.num : Rat) := by
  have e : q=(q.num : Rat)/((q.den : Int) : Rat) :=
    ((Rat.mkRat_eq_div q.num q.den).symm.trans (Rat.mkRat_self q)).symm
  have hd : (q.den : Rat)≠0 := by
    have := q.den_nz; intro h; apply this; exact_mod_cast h
  rw [Rat.intCast_natCast] at e
  conv => lhs; rw [e]
  grind

theorem den_lt_of_ratBits (q : Rat) (C : Nat) (h : Con.ratBits q≤C) : q.den<2^C := by
  have := lt_two_pow_bitLength q.den
  have h2 : SectionB.FiniteSchedule.bitLength q.den≤C := Nat.le_trans (Nat.le_max_right _ _) h
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) h2)

theorem num_lt_of_ratBits (q : Rat) (C : Nat) (h : Con.ratBits q≤C) : q.num.natAbs<2^C := by
  have := lt_two_pow_bitLength q.num.natAbs
  have h2 : SectionB.FiniteSchedule.bitLength q.num.natAbs≤C := Nat.le_trans (Nat.le_max_left _ _) h
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) h2)

/-- A rational with at most `C` bits is bounded by `2^C`. -/
theorem bounded_of_ratBits (q : Rat) (C : Nat) (h : Con.ratBits q≤C) : Bounded q (power C) := by
  have hn := num_lt_of_ratBits q C h
  have hm := rat_mul_den q
  have hd1 : (1:Rat)≤(q.den : Rat) := by
    have := Nat.pos_of_ne_zero q.den_nz; exact_mod_cast this
  have hP : ((q.num.natAbs : Nat) : Rat)<power C := by rw [←natCast_two_pow]; exact_mod_cast hn
  have habs : (q.num : Rat)≤((q.num.natAbs : Nat) : Rat) ∧ -((q.num.natAbs : Nat) : Rat)≤(q.num : Rat) := by
    rw [←Rat.intCast_natCast]
    constructor
    · exact Rat.intCast_le_intCast.mpr (by omega)
    · rw [←Rat.intCast_neg]; exact Rat.intCast_le_intCast.mpr (by omega)
  unfold Bounded
  by_cases hq : 0≤q
  · have := Rat.mul_le_mul_of_nonneg_left hd1 hq
    constructor <;> grind
  · have := Rat.mul_le_mul_of_nonneg_left hd1 (show 0≤-q by grind)
    constructor <;> grind

/-! ## 2. (R-bits): a nonzero orientation of points with `C`-bit coordinates is `≥ 2^-(12C)` -/

/-- Homogeneous 4×4 determinant with rows `(w_i, v_i)`. -/
def hdet (w1 w2 w3 w4 : Rat) (v1 v2 v3 v4 : Q3) : Rat :=
  w1*det3 v2 v3 v4-w2*det3 v1 v3 v4+w3*det3 v1 v2 v4-w4*det3 v1 v2 v3

theorem orient_hdet (p q r x : Q3) : orient p q r x=hdet 1 1 1 1 p q r x := by
  unfold orient hdet det3 dot3 cross3 sub3; grind

theorem hdet_scale (a b c d : Rat) (p q r x : Q3) :
    hdet a b c d (scale3 a p) (scale3 b q) (scale3 c r) (scale3 d x)=a*b*c*d*hdet 1 1 1 1 p q r x := by
  unfold hdet det3 dot3 cross3 scale3; grind

/-- The integer triple product and homogeneous determinant. -/
def det3Z (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) : Int :=
  (a2*b3-a3*b2)*c1+(a3*b1-a1*b3)*c2+(a1*b2-a2*b1)*c3

theorem det3_cast (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) :
    ((det3Z a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) : Rat)=
      det3 ⟨a1,a2,a3⟩ ⟨b1,b2,b3⟩ ⟨c1,c2,c3⟩ := by
  unfold det3Z det3 dot3 cross3
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul]
  try grind

/-- Integer homogeneous determinant (weights as natural numbers). -/
def hdetZ (w1 w2 w3 w4 : Nat) (a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 : Int) : Int :=
  (w1 : Int)*det3Z b1 b2 b3 c1 c2 c3 d1 d2 d3-(w2 : Int)*det3Z a1 a2 a3 c1 c2 c3 d1 d2 d3+
    (w3 : Int)*det3Z a1 a2 a3 b1 b2 b3 d1 d2 d3-(w4 : Int)*det3Z a1 a2 a3 b1 b2 b3 c1 c2 c3

theorem hdet_cast (w1 w2 w3 w4 : Nat) (a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 : Int) :
    hdet (w1 : Rat) (w2 : Rat) (w3 : Rat) (w4 : Rat) ⟨a1,a2,a3⟩ ⟨b1,b2,b3⟩ ⟨c1,c2,c3⟩ ⟨d1,d2,d3⟩=
      ((hdetZ w1 w2 w3 w4 a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 : Int) : Rat) := by
  unfold hdet hdetZ
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast,det3_cast]

/-- Denominator product of a point. -/
def dprod (p : Q3) : Nat := p.x.den*p.y.den*p.z.den

/-- The point scaled by its denominator product has integer coordinates. -/
theorem scale_dprod (p : Q3) : scale3 (dprod p : Rat) p=
    ⟨((p.x.num*p.y.den*p.z.den : Int) : Rat),((p.y.num*p.x.den*p.z.den : Int) : Rat),
      ((p.z.num*p.x.den*p.y.den : Int) : Rat)⟩ := by
  have hx := rat_mul_den p.x
  have hy := rat_mul_den p.y
  have hz := rat_mul_den p.z
  unfold scale3 dprod
  simp only [Q3.mk.injEq,Rat.natCast_mul,Rat.intCast_mul,Rat.intCast_natCast]
  refine ⟨?_,?_,?_⟩
  · rw [←hx]; grind
  · rw [←hy]; grind
  · rw [←hz]; grind

/-- `orient(p,q,r,x)` times the four denominator products is an integer. -/
theorem orient_integral (p q r x : Q3) : ∃ z : Int,
    orient p q r x*((dprod p : Rat)*(dprod q : Rat)*(dprod r : Rat)*(dprod x : Rat))=(z : Rat) := by
  have h := hdet_scale (dprod p : Rat) (dprod q : Rat) (dprod r : Rat) (dprod x : Rat) p q r x
  rw [scale_dprod,scale_dprod,scale_dprod,scale_dprod,hdet_cast] at h
  exact ⟨_,by rw [orient_hdet,Rat.mul_comm]; exact h.symm⟩

theorem dprod_le (p : Q3) (C : Nat) (hx : Con.ratBits p.x≤C) (hy : Con.ratBits p.y≤C)
    (hz : Con.ratBits p.z≤C) : dprod p≤2^(3*C) := by
  have a := den_lt_of_ratBits _ _ hx
  have b := den_lt_of_ratBits _ _ hy
  have c := den_lt_of_ratBits _ _ hz
  unfold dprod
  rw [show 3*C=C+C+C by omega,Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt a) (Nat.le_of_lt b)) (Nat.le_of_lt c)

/-- Every coordinate of `p` has at most `C` bits. -/
def PtBits (p : Q3) (C : Nat) : Prop := Con.ratBits p.x≤C ∧ Con.ratBits p.y≤C ∧ Con.ratBits p.z≤C

/-- **(R-bits).** If all four points have `C`-bit coordinates and the orientation is nonzero,
it is at least `2^-(12C)` in absolute value. -/
theorem orient_gap (p q r x : Q3) (C : Nat) (hp : PtBits p C) (hq : PtBits q C) (hr : PtBits r C)
    (hx : PtBits x C) (h0 : orient p q r x≠0) :
    1/power (12*C)≤orient p q r x ∨ orient p q r x≤-(1/power (12*C)) := by
  obtain ⟨z,hz⟩ := orient_integral p q r x
  have dp := dprod_le p C hp.1 hp.2.1 hp.2.2
  have dq := dprod_le q C hq.1 hq.2.1 hq.2.2
  have dr := dprod_le r C hr.1 hr.2.1 hr.2.2
  have dx := dprod_le x C hx.1 hx.2.1 hx.2.2
  have hM : dprod p*dprod q*dprod r*dprod x≤2^(12*C) := by
    rw [show 12*C=3*C+3*C+3*C+3*C by omega,Nat.pow_add,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul dp dq) dr) dx
  have pos : ∀ p : Q3, 0<dprod p := fun p => by
    unfold dprod
    exact Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero p.x.den_nz) (Nat.pos_of_ne_zero p.y.den_nz))
      (Nat.pos_of_ne_zero p.z.den_nz)
  have hMpos : (0:Rat)<(dprod p : Rat)*(dprod q : Rat)*(dprod r : Rat)*(dprod x : Rat) := by
    have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pos p) (pos q)) (pos r)) (pos x)
    have : (0:Rat)<((dprod p*dprod q*dprod r*dprod x : Nat) : Rat) := by exact_mod_cast this
    simpa only [Rat.natCast_mul] using this
  have hMle : (dprod p : Rat)*(dprod q : Rat)*(dprod r : Rat)*(dprod x : Rat)≤power (12*C) := by
    rw [←natCast_two_pow]
    have : ((dprod p*dprod q*dprod r*dprod x : Nat) : Rat)≤((2^(12*C) : Nat) : Rat) := by exact_mod_cast hM
    simpa only [Rat.natCast_mul] using this
  generalize (dprod p : Rat)*(dprod q : Rat)*(dprod r : Rat)*(dprod x : Rat)=M at hz hMpos hMle
  generalize orient p q r x=D at hz h0 ⊢
  have hP := power_pos (12*C)
  have hδ : (1/power (12*C))*power (12*C)=1 := by
    have := SectionC.DyadicBounds.power_ne_zero (12*C); grind
  have hδpos : 0<1/power (12*C) := inverse_positive _ hP
  have hz0 : z≠0 := by
    intro e; subst e; apply h0
    have : D*M=0 := by rw [hz]; rfl
    grind
  have m1 := Rat.mul_le_mul_of_nonneg_left hMle (Rat.le_of_lt hδpos)
  rcases Int.lt_or_gt_of_ne hz0 with hneg | hposz
  · right
    have hz1 : (z : Rat)≤-1 := by
      have := Rat.intCast_le_intCast.mpr (show z≤-1 by omega)
      rwa [Rat.intCast_neg,Rat.intCast_one] at this
    apply Classical.byContradiction
    intro hc
    have hlt : -(1/power (12*C))<D := by grind
    have := Rat.mul_lt_mul_of_pos_right hlt hMpos
    grind
  · left
    have hz1 : (1:Rat)≤(z : Rat) := by
      have := Rat.intCast_le_intCast.mpr (show 1≤z by omega)
      rwa [Rat.intCast_one] at this
    apply Classical.byContradiction
    intro hc
    have hlt : D<1/power (12*C) := by grind
    have := Rat.mul_lt_mul_of_pos_right hlt hMpos
    grind


/-! ## 3. (K): the schedule inequality -/

theorem power_9 : power 9=512 := by decide

theorem rat_lt_of_mul (X Y M : Rat) (hM : 0<M) (h : X*M<Y*M) : X<Y :=
  Classical.byContradiction fun hc => by
    have := Rat.mul_le_mul_of_nonneg_left (show Y≤X by grind) (Rat.le_of_lt hM)
    grind

/-- **(K)** for `B = 2^Cv`, `δ = 2^-(12 Cv)`, from `A + 100 ≤ 2k` and `296·Cv ≤ k`. -/
theorem schedule_gap (A Cv k : Nat) (h1 : A+100≤2*k) (h2 : 296*Cv≤k) :
    power A*(Con.squeezeOf k*Con.squeezeOf k)*(Con.squeezeOf k*Con.squeezeOf k)≤power Cv ∧
    336*(power A*(Con.squeezeOf k*Con.squeezeOf k)*(Con.squeezeOf k*Con.squeezeOf k))*power Cv*power Cv<
      Con.squeezeOf k*(1/power (12*Cv)) := by
  have hq := power_pos k
  have hs := squeezeOf_pos k
  have hsq : Con.squeezeOf k*power k=1 := by
    unfold Con.squeezeOf; have := SectionC.DyadicBounds.power_ne_zero k; grind
  have hd : (1/power (12*Cv))*power (12*Cv)=1 := by
    have := SectionC.DyadicBounds.power_ne_zero (12*Cv); grind
  have hA := power_pos A
  have hC := power_pos Cv
  have hD := power_pos (12*Cv)
  have hc1 := SectionC.DyadicBounds.power_one_le Cv
  generalize Con.squeezeOf k=s at hs hsq ⊢
  -- powers
  have e3 : power (3*k)=power k*power k*power k := by
    rw [show 3*k=k+k+k by omega,power_add,power_add]
  have e4 : power (4*k)=power k*power k*power k*power k := by
    rw [show 4*k=k+k+k+k by omega,power_add,power_add,power_add]
  have hbig : power (A+Cv+Cv+12*Cv+9)≤power (3*k) := power_mono _ _ (by omega)
  rw [power_add,power_add,power_add,power_add,power_9,e3] at hbig
  have hA4 : power A≤power (4*k) := power_mono _ _ (by omega)
  rw [e4] at hA4
  generalize power k=q at hq hsq e3 e4 hbig hA4
  generalize power A=a at hA hbig hA4 ⊢
  generalize power Cv=c at hC hc1 hbig ⊢
  generalize power (12*Cv)=d at hD hd hbig ⊢
  constructor
  · have m := Rat.mul_le_mul_of_nonneg_left hA4 (show 0≤(s*s)*(s*s) by
      have := Rat.mul_pos (Rat.mul_pos hs hs) (Rat.mul_pos hs hs); grind)
    have e : (s*s)*(s*s)*(q*q*q*q)=(s*q)*(s*q)*(s*q)*(s*q) := by grind
    rw [e,hsq] at m
    grind
  · have hM : 0<q*q*q*q*d := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hq hq) hq) hq) hD
    apply rat_lt_of_mul _ _ _ hM
    have eL : 336*(a*(s*s)*(s*s))*c*c*(q*q*q*q*d)=336*(a*c*c*d)*((s*q)*(s*q)*(s*q)*(s*q)) := by grind
    have eR : s*(1/d)*(q*q*q*q*d)=(s*q)*((1/d)*d)*(q*q*q) := by grind
    rw [eL,eR,hsq,hd]
    have hpos : 0<a*c*c*d := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hA hC) hC) hD
    grind

/-- The two schedule facts used by (K), from the Lean `squeezePower` of the constructor. -/
theorem schedule_facts (H : Interface.W → Nat) (x : Interface.W) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) :
    o.certificate.error+100≤2*(Con.schedule H x).k ∧ 296*Con.Cv o≤(Con.schedule H x).k := by
  rw [Con.schedule_k H x o hr]
  generalize hp : SectionB.FiniteSchedule.withDefaults (Interface.srcN x) (Interface.srcT x) (H x)
    o.certificate.error o.certificate.domain (Con.Cv o) (some (Con.Cp o))=p
  have hA : p.A=o.certificate.error := by rw [←hp]; rfl
  have hC : p.Cv=Con.Cv o := by rw [←hp]; rfl
  have hB : p.Bg=16*Con.Cv o+16 := by rw [←hp]; rfl
  have hdet := SectionB.FiniteSchedule.every_requirement p
    (SectionB.FiniteSchedule.determinantRequirement p) (by simp [SectionB.FiniteSchedule.requirements])
  have hg := SectionB.FiniteSchedule.every_requirement p
    (SectionB.FiniteSchedule.guardRequirement p) (by simp [SectionB.FiniteSchedule.requirements])
  have ht := SectionB.FiniteSchedule.twice_ceilDiv (p.A+SectionB.FiniteSchedule.determinantBits p+
    SectionB.FiniteSchedule.gammaExponent p+1+SectionB.FiniteSchedule.bitLength p.N+
    2*SectionB.FiniteSchedule.bitLength p.T)
  unfold SectionB.FiniteSchedule.determinantRequirement SectionB.FiniteSchedule.determinantBits at hdet
  unfold SectionB.FiniteSchedule.guardRequirement at hg
  unfold SectionB.FiniteSchedule.determinantBits at ht
  rw [hB,hC] at hg
  rw [hA] at ht hdet
  omega


/-! ## 4. Face labels: strictly sorted and in range -/

theorem base_distinct_labels :
    baseFaces.all (fun t => decide (t.1≠t.2.1 ∧ t.2.1≠t.2.2 ∧ t.1≠t.2.2))=true := by decide +kernel

theorem sortLabel_strict (x y z : Nat) (hd : x≠y ∧ y≠z ∧ x≠z) :
    (Con.sortLabel (x,y,z)).a<(Con.sortLabel (x,y,z)).b ∧ (Con.sortLabel (x,y,z)).b<(Con.sortLabel (x,y,z)).c := by
  delta Con.sortLabel; simp only; omega

theorem labels_distinct : ∀ n p q, 2≤p → p<q → ∀ t, t∈SectionD.SourceRows.labels p q n →
    t.1≠t.2.1 ∧ t.2.1≠t.2.2 ∧ t.1≠t.2.2
  | 0, p, _, hp, _, t, ht => by
    simp only [SectionD.SourceRows.labels,List.mem_singleton] at ht; subst ht; simp only; omega
  | n+1, p, q, hp, hpq, t, ht => by
    simp only [SectionD.SourceRows.labels,List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · simp only; omega
    · simp only; omega
    · exact labels_distinct n q (q+1) (by omega) (by omega) t ht

theorem shift_strict (N v w : Nat) (h : v<w) :
    SectionC.FixedGuardConstruction.sourceShift N v<SectionC.FixedGuardConstruction.sourceShift N w := by
  unfold SectionC.FixedGuardConstruction.sourceShift; split <;> split <;> omega

/-- Every face of `fullLabels N` has strictly sorted labels below `901 + N`. -/
theorem FL_sorted (N : Nat) (hN : 1≤N) (f : FacetLabel) (hf : f∈FL N) :
    f.a<f.b ∧ f.b<f.c ∧ f.c<901+N := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hf
  unfold SectionD.SourceReferenceSplice.fullLabels at ht
  rw [SectionD.SourceReferenceSplice.splice_mem] at ht
  rcases ht with ht | ht
  · obtain ⟨x,y,z⟩ := t
    have hd := labels_distinct N 2 285 (by omega) (by omega) _ ht
    have hs := sortLabel_strict x y z hd
    have hc := ((source_rows N 2 285 (by omega) (by omega)).1 _ (List.mem_map.mpr ⟨_,ht,rfl⟩)).2
    omega
  · unfold SectionD.SourceReferenceSplice.fixedLabels at ht
    rw [←List.map_drop] at ht
    obtain ⟨t0,ht0,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,y,z⟩ := t0
    have hd := List.all_eq_true.mp base_distinct_labels _ ht0
    simp only [decide_eq_true_eq] at hd
    have hb := base_le _ ht0
    simp only at hb
    have e : Con.sortLabel (SectionC.HistoryPlan.mapLabels (SectionC.FixedGuardConstruction.sourceShift N) (x,y,z))=
        mapFL (SectionC.FixedGuardConstruction.sourceShift N) (Con.sortLabel (x,y,z)) :=
      sortLabel_map_mono _ (sourceShift_mono N) x y z
    rw [e]
    have hs := sortLabel_strict x y z hd
    have hm := sortLabel_mem x y z
    unfold mapFL
    refine ⟨shift_strict N _ _ hs.1,shift_strict N _ _ hs.2,?_⟩
    have : (Con.sortLabel (x,y,z)).c≤900 := by omega
    show SectionC.FixedGuardConstruction.sourceShift N (Con.sortLabel (x,y,z)).c<901+N
    unfold SectionC.FixedGuardConstruction.sourceShift; split <;> omega

/-! ## 5. Gaps from strict supports, the box, and Theorem V from strict supports -/

theorem refList_pt (o : SectionD.BinarySourceAssembly.Output) (v : Nat) (hv : v<Con.vertexCount o) :
    pointAt (refList o) v=Con.refPoint o v := pointAt_map_range _ _ _ hv

theorem refList_len (o : SectionD.BinarySourceAssembly.Output) : (refList o).length=Con.vertexCount o := by
  simp only [refList,List.length_map,List.length_range]

theorem ptBits_ref (o : SectionD.BinarySourceAssembly.Output) (v : Nat) (hv : v<Con.vertexCount o) :
    PtBits (pointAt (refList o) v) (Con.Cv o) := by
  rw [refList_pt o v hv]; exact Con.ratBits_le_Cv o v hv

/-- Strict support at the reference gives the gap `2^-(12 C_v)` (via (R-bits)). -/
theorem gap_of_strict (o : SectionD.BinarySourceAssembly.Output) (a b c : Nat) (ha : a<Con.vertexCount o)
    (hb : b<Con.vertexCount o) (hc : c<Con.vertexCount o) (hst : StrictTri (refList o) a b c) :
    GapTri (refList o) a b c (1/power (12*Con.Cv o)) := by
  have hδ : 0<1/power (12*Con.Cv o) := inverse_positive _ (power_pos _)
  unfold StrictTri at hst
  unfold GapTri
  rw [refList_len] at hst ⊢
  rcases hst with h | h
  · left
    intro x hx h1 h2 h3
    have hp := h x hx h1 h2 h3
    rcases orient_gap _ _ _ _ (Con.Cv o) (ptBits_ref o a ha) (ptBits_ref o b hb) (ptBits_ref o c hc)
      (ptBits_ref o x hx) (by unfold ori at hp; grind) with g | g
    · exact g
    · unfold ori at hp; grind
  · right
    intro x hx h1 h2 h3
    have hp := h x hx h1 h2 h3
    rcases orient_gap _ _ _ _ (Con.Cv o) (ptBits_ref o a ha) (ptBits_ref o b hb) (ptBits_ref o c hc)
      (ptBits_ref o x hx) (by unfold ori at hp; grind) with g | g
    · unfold ori at hp; grind
    · exact g

/-- **(B)** with `B = 2^{C_v}`: the reference scaled to height `s ≤ 1` is bounded by `2^{C_v}`. -/
theorem box_ref (H : Interface.W → Nat) (x : Interface.W) (o : SectionD.BinarySourceAssembly.Output)
    (v : Nat) (hv : v<Con.vertexCount o) :
    VBounded (scaleZ (squeezeAt H x) (Con.refPoint o v)) (power (Con.Cv o)) := by
  obtain ⟨bx,by',bz⟩ := Con.ratBits_le_Cv o v hv
  have hs := squeezeOf_pos (Con.schedule H x).k
  have hs1 := squeezeOf_le_one (Con.schedule H x).k
  refine ⟨bounded_of_ratBits _ _ bx,bounded_of_ratBits _ _ by',?_⟩
  have h := bounded_scale (squeezeAt H x) _ _ (by unfold squeezeAt; grind) (bounded_of_ratBits _ _ bz)
  apply bounded_mono _ _ _ h
  have hP := power_pos (Con.Cv o)
  have m := Rat.mul_nonneg (show 0≤1-squeezeAt H x by unfold squeezeAt; grind) (Rat.le_of_lt hP)
  grind

/-- **Theorem V reduced to strict supports at the reference** (for every `H`): (D), (C), (B),
(K) and the gap (R-bits) are theorems; the only hypothesis is that every constructed face is
strictly supporting for the reference points (Proposition V4). -/
theorem theoremV_of_strict (H : Interface.W → Nat)
    (hstrict : ∀ x src o, BinarySource.parse x=some src → Con.reference H x=some o →
      ∀ f, f∈(Con.physicalBody H x).faces.map Prod.fst → StrictTri (refList o) f.a f.b f.c) :
    Interface.TheoremVSpec (Con.bodyData H) := by
  apply theoremV_of_gaps H
  intro x src o hx hr
  have hlen := refList_length H x src hx o hr
  have hcount : Con.vertexCount o=901+Interface.srcN x := by rw [←hlen,refList_len]
  obtain ⟨hK1,hK2⟩ := schedule_facts H x o hr
  obtain ⟨heB,hineq⟩ := schedule_gap _ _ _ hK1 hK2
  refine ⟨1/power (12*Con.Cv o),power (Con.Cv o),?_,box_ref H x o,heB,hineq⟩
  intro f hf
  obtain ⟨h1,h2,h3⟩ := FL_sorted _ (srcN_pos x src hx) f ((faces_perm H x src hx).mem_iff.mp hf)
  refine ⟨h1,h2,by omega,gap_of_strict o _ _ _ (by omega) (by omega) (by omega) (hstrict x src o hx hr f hf)⟩

end ConvexUnfolding.SectionI.Val
