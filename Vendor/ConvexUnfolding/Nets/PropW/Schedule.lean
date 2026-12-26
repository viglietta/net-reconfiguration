module

public import ConvexUnfolding.Nets.Body.Spec

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, step 0: the schedule inequalities (K1)–(K3) for the frozen constructor

Module `ConvexUnfolding.Nets.PropW.Schedule`, namespace `ConvexUnfolding.SectionI.PropW`.

The design notes §1.3 uses three inequalities on the squeeze exponent `k`:

* (K1) `2k ≥ 2070 + 2 log₂ T`,
* (K2) `2k ≥ a_dom`,
* (K3) `2k ≥ a_err + 2823 + 2 log₂ T`.

Proved here for CON's frozen `Con.schedule H x` at every valid word with `Con.reference H x = some o`
(every `H`, `a_err = o.certificate.error`, `a_dom = o.certificate.domain`), in the stronger form
that `FiniteSchedule.squeezePower` actually gives, with `bitLength T` in place of `log₂ T`
(`T ≤ 2^bitLength T`):

* `schedule_K1`: `66469 + 4·bitLength N + 2·bitLength T + 8·compressionBits H ≤ k`
  (hence `2k ≥ 2070 + 2·bitLength T` with an enormous reserve);
* `schedule_K2`: `a_dom ≤ 2k`;
* `schedule_K3`: `a_err + 58277 + bitLength N + 2·bitLength T ≤ 2k`;
* `squeeze_sq`, `error_scale`: with `s = squeezeOf k` and `t = s·s`: `t = 1/2^(2k)` and
  `2^a_err · t ≤ 1/2^(58277 + 2·bitLength T)`, i.e. the coordinate error `2^a_err t²` of
  `Con.physical_near_reference` is at most `t / 2^(58277+2·bitLength T)`.

Nothing geometric is proved here.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

/-- The determinant requirement contains at least `11672 + 4·bitLength(1799+2N)` fixed bits. -/
theorem reference_le (p : Inputs) :
    65550+917+p.marginLossBits+4*bitLength p.N+2*bitLength p.T+8*compressionBits p.H ≤ squeezePower p := by
  have h := every_requirement p (referenceRequirement p)
    (by unfold requirements; exact List.mem_cons_self)
  unfold referenceRequirement at h
  omega

theorem determinant_le (p : Inputs) :
    p.A+p.marginLossBits+58275+bitLength p.N+2*bitLength p.T ≤ 2*squeezePower p := by
  have h := (squeeze_constraints p).2.2.1
  have hc : 3329 ≤ compressionBits p.H := by
    unfold compressionBits rowGapExponent reliefExponent; omega
  have hd : 917+compressionBits p.H ≤ denominatorBits p := by
    unfold denominatorBits
    cases p.Cp with
    | none => simp only []; omega
    | some c => simp only []; omega
  unfold determinantBits gammaExponent at h
  omega

theorem reference_le_defaults (N T H A A0 Cv : Nat) (Cp : Option Nat) :
    66469+4*bitLength N+2*bitLength T+8*compressionBits H ≤ squeezePower (withDefaults N T H A A0 Cv Cp) := by
  have h := reference_le (withDefaults N T H A A0 Cv Cp)
  have e2 : (withDefaults N T H A A0 Cv Cp).marginLossBits=2 := rfl
  have e3 : (withDefaults N T H A A0 Cv Cp).N=N := rfl
  have e4 : (withDefaults N T H A A0 Cv Cp).T=T := rfl
  have e5 : (withDefaults N T H A A0 Cv Cp).H=H := rfl
  rw [e2, e3, e4, e5] at h
  omega

theorem determinant_le_defaults (N T H A A0 Cv : Nat) (Cp : Option Nat) :
    A+58277+bitLength N+2*bitLength T ≤ 2*squeezePower (withDefaults N T H A A0 Cv Cp) := by
  have h := determinant_le (withDefaults N T H A A0 Cv Cp)
  have e1 : (withDefaults N T H A A0 Cv Cp).A=A := rfl
  have e2 : (withDefaults N T H A A0 Cv Cp).marginLossBits=2 := rfl
  have e3 : (withDefaults N T H A A0 Cv Cp).N=N := rfl
  have e4 : (withDefaults N T H A A0 Cv Cp).T=T := rfl
  rw [e1, e2, e3, e4] at h
  simpa [Nat.add_assoc] using h

theorem schedule_K1 (H : W → Nat) (x : W) (o : Output) (hr : Con.reference H x=some o) :
    66469+4*bitLength (srcN x)+2*bitLength (srcT x)+8*compressionBits (H x) ≤
      (Con.schedule H x).k := by
  rw [Con.schedule_k H x o hr]
  exact reference_le_defaults _ _ _ _ _ _ _

theorem schedule_K2 (H : W → Nat) (x : W) (o : Output) (hr : Con.reference H x=some o) :
    o.certificate.domain ≤ 2*(Con.schedule H x).k := by
  rw [Con.schedule_k H x o hr]
  exact (squeeze_constraints (withDefaults (srcN x) (srcT x) (H x) o.certificate.error
      o.certificate.domain (Con.Cv o) (some (Con.Cp o)))).1

theorem schedule_K3 (H : W → Nat) (x : W) (o : Output) (hr : Con.reference H x=some o) :
    o.certificate.error+58277+bitLength (srcN x)+2*bitLength (srcT x) ≤ 2*(Con.schedule H x).k := by
  rw [Con.schedule_k H x o hr]
  exact determinant_le_defaults _ _ _ _ _ _ _

theorem squeeze_sq (k : Nat) : Con.squeezeOf k*Con.squeezeOf k=1/power (2*k) := by
  unfold Con.squeezeOf
  rw [show 2*k=k+k by omega, power_add]
  have h := power_pos k
  have h2 : power k*power k ≠ 0 := by have := Rat.mul_pos h h; grind
  simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]

/-- `2^a · 2^-(2k) ≤ 2^-m` whenever `a + m ≤ 2k`: the error scale of (K3). -/
theorem scale_le (a m k : Nat) (h : a+m ≤ 2*k) : power a*(1/power (2*k)) ≤ 1/power m := by
  obtain ⟨r,hr⟩ : ∃ r, 2*k=a+m+r := ⟨2*k-(a+m), by omega⟩
  rw [hr, power_add, power_add]
  have ha := power_pos a
  have hm := power_pos m
  have hrr := power_pos r
  have h1 : (1:Rat) ≤ power r := power_one_le r
  have hprod : 0 < power a*power m := Rat.mul_pos ha hm
  -- multiply out: power a * (1/(pa*pm*pr)) = 1/(pm*pr) ≤ 1/pm
  have e : power a*(1/(power a*power m*power r))*(power m*power r)=1 := by
    have hne : power a*power m*power r ≠ 0 := by have := Rat.mul_pos hprod hrr; grind
    rw [Rat.div_def, Rat.one_mul]
    have : power a*(power a*power m*power r)⁻¹*(power m*power r)=
        (power a*power m*power r)*(power a*power m*power r)⁻¹ := by grind
    rw [this, Rat.mul_inv_cancel _ hne]
  have hpos : 0 < power m*power r := Rat.mul_pos hm hrr
  have e2 : 1/power m*(power m*power r)=power r := by
    rw [Rat.div_def, Rat.one_mul]
    have hne : power m ≠ 0 := power_ne_zero m
    have : (power m)⁻¹*(power m*power r)=((power m)⁻¹*power m)*power r := by grind
    rw [this, Rat.inv_mul_cancel _ hne, Rat.one_mul]
  apply Rat.le_of_mul_le_mul_right _ hpos
  rw [e, e2]
  exact h1

/-- The coordinate error scale at the scheduled squeeze. -/
theorem error_scale (H : W → Nat) (x : W) (o : Output) (hr : Con.reference H x=some o) :
    power o.certificate.error*(Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k) ≤
      1/power (58277+2*bitLength (srcT x)) := by
  rw [squeeze_sq]
  apply scale_le
  have := schedule_K3 H x o hr
  omega

end ConvexUnfolding.SectionI.PropW
