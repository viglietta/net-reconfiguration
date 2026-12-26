module

public import ConvexUnfolding.Nets.Heights.CoeffHeight
public import ConvexUnfolding.Polyhedron.DyadicBounds

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Using a larger height `H̄ ≥ H`: monotonicity and the one-point selector

Module `ConvexUnfolding.Nets.Heights.Monotone`,
namespace `ConvexUnfolding.SectionI.HGT`.

What is proved (no hypotheses beyond those displayed):

1. **Schedule exponents are monotone in `H`**: `reliefExponent`, `rowGapExponent`,
   `compressionBits`, `virtualGapExponent`, and
   `squeezePower (withDefaults N T H A A0 Cv Cp)` is monotone in `H`, `A`, `A0`, `Cv`
   jointly (`squeezePower_mono`). The four Python schedule implications
   (`FiniteSchedule.squeeze_constraints`) hold for every input record, so they hold at `H̄`.
2. **The selector works for every `H' ≥ H`** (ALL_MASK_BIJECTION Lemma 6.8 / Python
   `select_reliefs`): if every coefficient of a polynomial `p` has `Height H`, its first nonzero
   coefficient has index `d`, and `t = 2^-(2H'+12)` with `H ≤ H'`, then `p(t)` has the sign of
   `p_d` and `|p(t)| ≥ t^d / 2^(H+1)` (`selector_pos`, `selector_neg`); for `d ≤ 272` this is
   `≥ 2^-rowGapExponent H'` (`selector_gap`). So replacing the Python `H` by any larger `H̄`
   (as CON does with `coeffHeight`) keeps every row sign and the gap `2^-J(H̄)`.

`evalPoly p t` is Horner's rule (the same value as Python `evaluate_polynomial`).
Nothing here is about T/H1/H2 or the FIB margins.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.HGT

open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionC.DyadicBounds

/-! ## 1. Schedule monotonicity -/

theorem reliefExponent_mono {H H' : Nat} (h : H≤H') : reliefExponent H≤reliefExponent H' := by
  unfold reliefExponent; omega
theorem rowGapExponent_mono {H H' : Nat} (h : H≤H') : rowGapExponent H≤rowGapExponent H' := by
  unfold rowGapExponent reliefExponent; omega
theorem compressionBits_mono {H H' : Nat} (h : H≤H') : compressionBits H≤compressionBits H' := by
  unfold compressionBits rowGapExponent reliefExponent; omega
theorem virtualGapExponent_mono {H H' : Nat} (h : H≤H') :
    virtualGapExponent H≤virtualGapExponent H' := by
  unfold virtualGapExponent rowGapExponent reliefExponent; omega

theorem mx {a b c d : Nat} (h1 : a≤c) (h2 : b≤d) : max a b≤max c d := by omega

theorem ceilDiv_mono {a b : Nat} (c : Nat) (h : a≤b) : ceilDiv a c≤ceilDiv b c := by
  unfold ceilDiv; exact Nat.div_le_div_right (by omega)

/-- `squeezePower` is monotone in `H`, `A`, `A0`, `Cv` (same `N`, `T`, `Cp`). -/
theorem squeezePower_mono (N T : Nat) (Cp : Option Nat) {H H' A A' A0 A0' Cv Cv' : Nat}
    (hH : H≤H') (hA : A≤A') (hA0 : A0≤A0') (hCv : Cv≤Cv') :
    squeezePower (withDefaults N T H A A0 Cv Cp)≤squeezePower (withDefaults N T H' A' A0' Cv' Cp) := by
  generalize hp : withDefaults N T H A A0 Cv Cp = p
  generalize hq : withDefaults N T H' A' A0' Cv' Cp = q
  have pN : p.N=q.N := by rw [← hp,← hq]; rfl
  have pT : p.T=q.T := by rw [← hp,← hq]; rfl
  have pH : p.H≤q.H := by rw [← hp,← hq]; exact hH
  have pA : p.A≤q.A := by rw [← hp,← hq]; exact hA
  have pA0 : p.A0≤q.A0 := by rw [← hp,← hq]; exact hA0
  have pCv : p.Cv≤q.Cv := by rw [← hp,← hq]; exact hCv
  have pBg : p.Bg≤q.Bg := by rw [← hp,← hq]; show 16*Cv+16≤16*Cv'+16; omega
  have pm : p.marginLossBits=q.marginLossBits := by rw [← hp,← hq]; rfl
  have pCp : p.Cp=q.Cp := by rw [← hp,← hq]; rfl
  have hc := compressionBits_mono pH
  have hr := rowGapExponent_mono pH
  have hv := virtualGapExponent_mono pH
  have hd : denominatorBits p≤denominatorBits q := by
    unfold denominatorBits; rw [pCp,pN,pT]
    cases q.Cp <;> simp only <;> omega
  have hdet : determinantBits p≤determinantBits q := by unfold determinantBits; rw [pN]; omega
  have h1 : referenceRequirement p≤referenceRequirement q := by
    unfold referenceRequirement; rw [pN,pT,pm]; omega
  have h2 : rootRequirement p≤rootRequirement q := by
    unfold rootRequirement; rw [pN]; exact ceilDiv_mono 2 (by omega)
  have h3 : virtualRequirement p≤virtualRequirement q := by
    unfold virtualRequirement; rw [pN]; exact ceilDiv_mono 2 (by omega)
  have h4 : guardRequirement p≤guardRequirement q := by unfold guardRequirement; rw [pT]; omega
  have h5 : domainRequirement p≤domainRequirement q := by unfold domainRequirement; exact ceilDiv_mono 2 pA0
  have h6 : neighborhoodRequirement p≤neighborhoodRequirement q := by
    unfold neighborhoodRequirement; exact ceilDiv_mono 4 (by omega)
  have hg : gammaExponent p≤gammaExponent q := by unfold gammaExponent; rw [pm]; omega
  have h7 : determinantRequirement p≤determinantRequirement q := by
    unfold determinantRequirement; rw [pN,pT]; exact ceilDiv_mono 2 (by omega)
  have h8 : supportRequirement p≤supportRequirement q := by
    unfold supportRequirement; exact ceilDiv_mono 3 (by omega)
  unfold squeezePower
  exact mx h1 (mx h2 (mx h3 (mx h4 (mx h5 (mx h6 (mx h7 h8))))))

/-! ## 2. Coefficient magnitudes from `Height` -/

theorem num_eq_mul_den (q : Rat) : (q.num : Rat)=q*(q.den : Rat) := by
  have h1 : (q.num : Rat)/((q.den : Int) : Rat)=q := by
    rw [← Rat.divInt_eq_div]; exact Rat.num_divInt_den q
  have hd : ((q.den : Int) : Rat)=(q.den : Rat) := Rat.intCast_natCast _
  rw [hd] at h1
  have hne : (q.den : Rat)≠0 := by
    have : (0:Rat)<(q.den:Rat) := by exact_mod_cast q.den_pos
    grind
  have h2 := Rat.div_mul_cancel (a:=(q.num : Rat)) hne
  rw [h1] at h2
  exact h2.symm

theorem height_le_power {H : Nat} {q : Rat} (h : Height H q) : q≤power H ∧ -power H≤q := by
  have e := num_eq_mul_den q
  have hden1 : (1:Rat)≤(q.den:Rat) := by exact_mod_cast q.den_pos
  have hnum : (q.num.natAbs : Rat)≤power H := by
    unfold power; exact_mod_cast h.1
  have hab1 : (q.num : Rat)≤(q.num.natAbs : Rat) := by
    have h : q.num≤((q.num.natAbs : Nat) : Int) := Int.le_natAbs
    have := Rat.intCast_le_intCast.mpr h
    rwa [Rat.intCast_natCast] at this
  have hab2 : -(q.num.natAbs : Rat)≤(q.num : Rat) := by
    have h0 := Int.le_natAbs (a:=-q.num)
    rw [Int.natAbs_neg] at h0
    have h : -((q.num.natAbs : Nat) : Int)≤q.num := by omega
    have := Rat.intCast_le_intCast.mpr h
    rwa [Rat.intCast_neg,Rat.intCast_natCast] at this
  constructor
  · by_cases hq : 0≤q
    · have := Rat.mul_le_mul_of_nonneg_left hden1 hq
      grind
    · have := power_pos H; grind
  · by_cases hq : 0≤q
    · have := power_pos H; grind
    · have hq' : 0≤-q := by grind
      have := Rat.mul_le_mul_of_nonneg_left hden1 hq'
      grind

theorem height_pos_lower {H : Nat} {q : Rat} (h : Height H q) (hq : 0<q) : radius H≤q := by
  have e := num_eq_mul_den q
  have hnum0 : 0≤q.num := Rat.num_nonneg.mpr (Rat.le_of_lt hq)
  have hnz : q.num≠0 := by intro h0; rw [Rat.num_eq_zero] at h0; grind
  have hnum1 : (1:Rat)≤(q.num : Rat) := by
    have : (1:Int)≤q.num := by omega
    exact_mod_cast this
  have hden : (q.den:Rat)≤power H := by unfold power; exact_mod_cast h.2
  have h1 := Rat.mul_le_mul_of_nonneg_left hden (Rat.le_of_lt hq)
  have hr := radius_power H
  have hr0 := radius_nonneg H
  -- q*power H ≥ 1, so q = q*power H*radius H ≥ radius H
  have h2 : (1:Rat)≤q*power H := by grind
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 hr0
  have : radius H*(q*power H)=q*(radius H*power H) := by grind
  grind

theorem height_neg_upper {H : Nat} {q : Rat} (h : Height H q) (hq : q<0) : q≤-radius H := by
  have h' : Height H (-q) := height_neg h
  have := height_pos_lower h' (by grind)
  grind

theorem radius_add (a b : Nat) : radius (a+b)=radius a*radius b := by
  unfold radius; rw [power_add]
  simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev]
  exact Rat.mul_comm _ _

theorem radius_pow (R : Nat) : ∀ d : Nat, (radius R)^d=radius (R*d)
  | 0 => by rw [Rat.pow_zero,Nat.mul_zero,radius_zero]
  | d+1 => by rw [Rat.pow_succ,radius_pow R d,Nat.mul_succ,radius_add]

/-! ## 3. Horner evaluation and the dominant first term -/

/-- Horner evaluation `p_0 + t (p_1 + t (p_2 + ...))` (Python `evaluate_polynomial`). -/
def evalPoly (p : List Rat) (t : Rat) : Rat := p.foldr (fun c acc => c+t*acc) 0

theorem evalPoly_tail_bound (B t : Rat) (hB : 0≤B) (ht0 : 0≤t) (ht : t≤1/2) :
    ∀ l : List Rat, (∀ c, c∈l → c≤B ∧ -B≤c) → evalPoly l t≤2*B ∧ -(2*B)≤evalPoly l t
  | [], _ => by simp only [evalPoly,List.foldr_nil]; grind
  | c::l, hl => by
    have ih := evalPoly_tail_bound B t hB ht0 ht l (fun c' hc' => hl c' (by simp [hc']))
    have hc := hl c (by simp)
    simp only [evalPoly,List.foldr_cons] at ih ⊢
    generalize l.foldr (fun c acc => c+t*acc) 0 = e at ih ⊢
    have h1 : t*e≤t*(2*B) := Rat.mul_le_mul_of_nonneg_left ih.1 ht0
    have h2 : t*(-(2*B))≤t*e := Rat.mul_le_mul_of_nonneg_left ih.2 ht0
    have h3 : t*(2*B)≤(1/2)*(2*B) := by
      have := Rat.mul_le_mul_of_nonneg_left ht (show 0≤2*B by grind)
      grind
    grind

theorem evalPoly_zeros (d : Nat) (l : List Rat) (t : Rat) :
    evalPoly (List.replicate d 0++l) t=t^d*evalPoly l t := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ,List.cons_append]
    simp only [evalPoly,List.foldr_cons] at ih ⊢
    rw [ih,Rat.pow_succ]; grind

/-- The key estimate behind the selector, for the polynomial `p_d + t·(tail)`. -/
theorem lead_dominates {H H' : Nat} (hHH : H≤H') (c : Rat) (l : List Rat)
    (hc : Height H c) (hl : ∀ q, q∈l → Height H q) :
    (0<c → radius H/2≤c+radius (reliefExponent H')*evalPoly l (radius (reliefExponent H'))) ∧
    (c<0 → c+radius (reliefExponent H')*evalPoly l (radius (reliefExponent H'))≤-(radius H/2)) := by
  generalize ht : radius (reliefExponent H') = t
  have ht0 : 0≤t := by rw [← ht]; exact radius_nonneg _
  have hthalf : t≤1/2 := by
    rw [← ht]
    have := radius_mono 1 (reliefExponent H') (by unfold reliefExponent; omega)
    have h1 : radius 1=1/2 := by unfold radius power; grind
    grind
  have hB := evalPoly_tail_bound (power H) t (power_nonneg H) ht0 hthalf l
    (fun q hq => height_le_power (hl q hq))
  generalize evalPoly l t = e at hB
  -- t * 2^(H+1) ≤ radius H / 4
  have key : t*(2*power H)≤radius H/4 := by
    rw [← ht]
    have hsplit : reliefExponent H'=(reliefExponent H'-H-3)+(H+1)+2 := by
      unfold reliefExponent; omega
    rw [hsplit,radius_add,radius_add]
    have h1 : radius (H+1)*(2*power H)=1 := by
      have := radius_power H
      rw [radius_successor]; grind
    have h2 : radius 2=1/4 := by unfold radius power; decide +kernel
    have h3 : radius (reliefExponent H'-H-3)≤1 := radius_le_one _
    have h0 := radius_nonneg (reliefExponent H'-H-3)
    have e : radius (reliefExponent H'-H-3)*radius (H+1)*radius 2*(2*power H)=
        radius (reliefExponent H'-H-3)*(radius (H+1)*(2*power H))*radius 2 := by grind
    rw [e,h1,h2]
    have hr0 := radius_nonneg H
    have h4 := radius_power H
    -- radius H ≥ ... : need radius(..)*1*(1/4) ≤ radius H / 4 ; requires radius(..) ≤ radius H? no:
    -- use radius(R-H-3) ≤ radius 0 = 1 is too weak; instead R-H-3 ≥ H so radius(R-H-3) ≤ radius H
    have h5 : radius (reliefExponent H'-H-3)≤radius H :=
      radius_mono _ _ (by unfold reliefExponent; omega)
    grind
  have hte1 : t*e≤t*(2*power H) := Rat.mul_le_mul_of_nonneg_left hB.1 ht0
  have hte2 : t*(-(2*power H))≤t*e := Rat.mul_le_mul_of_nonneg_left hB.2 ht0
  have hr0 := radius_nonneg H
  constructor
  · intro hc0
    have := height_pos_lower hc hc0
    grind
  · intro hc0
    have := height_neg_upper hc hc0
    grind

/-- **Selector, positive leading coefficient.** -/
theorem selector_pos {H H' : Nat} (hHH : H≤H') (d : Nat) (c : Rat) (l : List Rat)
    (hc : Height H c) (hl : ∀ q, q∈l → Height H q) (hc0 : 0<c) :
    (radius (reliefExponent H'))^d*(radius H/2)≤
      evalPoly (List.replicate d 0++c::l) (radius (reliefExponent H')) := by
  rw [evalPoly_zeros]
  have := (lead_dominates hHH c l hc hl).1 hc0
  have hp : 0≤(radius (reliefExponent H'))^d := Rat.pow_nonneg (radius_nonneg _)
  have := Rat.mul_le_mul_of_nonneg_left this hp
  simpa [evalPoly,List.foldr_cons] using this

/-- **Selector, negative leading coefficient.** -/
theorem selector_neg {H H' : Nat} (hHH : H≤H') (d : Nat) (c : Rat) (l : List Rat)
    (hc : Height H c) (hl : ∀ q, q∈l → Height H q) (hc0 : c<0) :
    evalPoly (List.replicate d 0++c::l) (radius (reliefExponent H'))≤
      -((radius (reliefExponent H'))^d*(radius H/2)) := by
  rw [evalPoly_zeros]
  have h := (lead_dominates hHH c l hc hl).2 hc0
  have hp : 0≤(radius (reliefExponent H'))^d := Rat.pow_nonneg (radius_nonneg _)
  have := Rat.mul_le_mul_of_nonneg_left h hp
  simp only [evalPoly,List.foldr_cons] at this ⊢
  grind

/-- **The row gap**: for `d ≤ 272`, `t^d · 2^-(H+1) ≥ 2^-rowGapExponent H'` (`H ≤ H'`). -/
theorem selector_gap {H H' : Nat} (hHH : H≤H') (d : Nat) (hd : d≤272) :
    radius (rowGapExponent H')≤(radius (reliefExponent H'))^d*(radius H/2) := by
  rw [radius_pow,← radius_successor,← radius_add]
  apply radius_mono
  have : reliefExponent H'*d≤reliefExponent H'*272 := Nat.mul_le_mul_left _ hd
  unfold rowGapExponent reliefExponent at *
  omega

end ConvexUnfolding.SectionI.HGT
