module

public import ConvexUnfolding.Nets.TheoremT.RAlg

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Corrected numerical instantiation of Theorem T: the G3 remainder enters linearly

Module `ConvexUnfolding.Nets.TheoremT.NumSplit`, namespace `ConvexUnfolding.SectionI.TheoremT`.

**Why.** `ConvexUnfolding.Nets.TheoremT.ConInst.corT_con_body` bounds `remT ≤ t²·KC` using `t ≤ 1` only, so `KC` contains the G3
coefficient `s2 = g3Const·(4·2^A+1)` up to the sixth power (`cornerE2` is cubic in `s2`, `remK` quadratic in
`cornerE2`). Its conditions `KC ≤ 2^M`, `M ≤ A + ell + 1` therefore force `6A ≲ A + ell`, which fails as soon as
`A > ell/5` (`A = o.certificate.error`): the pair (`hK`, `hMrow`) is unsatisfiable for large `A`. Here the
G3 remainder `σ = ρ·t` (`ρ = s2·t`) is kept as a separate small quantity:

* `cornerE_split`: `cornerE t Z (Wi ρ t) Hh Zc Hη (ρ t) D ≤ t·(eTC·t + eRC·ρ)` for `0 ≤ t, ρ ≤ 1`;
* `remT_split`: `remT t E … ≤ t·(t·K1C + ρ·K2C)` whenever `E ≤ t·(e_t t + e_r ρ)`;
* `small_sched`: from `A + 100 ≤ 2k`, `296·C ≤ k` and `60 P ≤ 2^100`, with `t = 2^-2k`:
  W3's smallness conditions `4·2^A t² + t² ≤ 1` and `12P(4·2^A t² + t²) ≤ 2^-(8C)`;
* `gammaFHT_le_one`, `s2C_le`.

So only `ρ·K2C` carries `2^A` (once), and the conditions become `K1C ≤ 2^M1` with an `A`-free row and
`10·g3Const·(K2C+1) ≤ 2^M2` with `M2 ≤ ell` (see `ConvexUnfolding.Nets.TheoremT.Discharge`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open ConvexUnfolding.PlaneRigidity ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionI.PropW

/-- `D·(Z + Wi)`. -/
def qB (Z Wi : Rat) (D : Nat) : Rat := (D : Rat)*(Z+Wi)
/-- `t`-coefficient of the corner error. -/
def eTC (Z Wi Hh Zc Hη : Rat) (D : Nat) : Rat :=
  ((D : Rat)+1)*(2*Zc*Hh*(qB Z Wi D*qB Z Wi D)+(Hη+1)*(Hh*((D : Rat)*Z)+2*Hh*(qB Z Wi D*qB Z Wi D+(D : Rat)*Wi)))
/-- `ρ`-coefficient of the corner error (`ρ = σ/t`, `σ` the G3 remainder). -/
def eRC (Wi Hh Zc : Rat) (D : Nat) : Rat := ((D : Rat)+1)*(2*Zc*Hh*((D : Rat)*Wi)+Hh)
/-- `t`-coefficient of `remT/t` (plus the smallness term `D·Wi·(Hη+1)`). -/
def K1C (Z Wi Hh Zc Hη Bw A0 A1 B0 B1 : Rat) (D : Nat) : Rat :=
  A1*B1+2*Bw*(eTC Z Wi Hh Zc Hη D+eRC Wi Hh Zc D)*(A1+B1)+
    4*Bw*Bw*((eTC Z Wi Hh Zc Hη D+eRC Wi Hh Zc D)*(eTC Z Wi Hh Zc Hη D+eRC Wi Hh Zc D))+
    2*Bw*(A0+B0)*eTC Z Wi Hh Zc Hη D+(D : Rat)*(Wi*(Hη+1))
/-- `ρ`-coefficient of `remT/t`. -/
def K2C (Wi Hh Zc Bw A0 B0 : Rat) (D : Nat) : Rat := 2*Bw*(A0+B0)*eRC Wi Hh Zc D

theorem cornerE_split (t ρ Z Wi Hh Zc Hη : Rat) (D : Nat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hZ : 0 ≤ Z) (hW : 0 ≤ Wi) (hH : 0 ≤ Hh) (hZc : 0 ≤ Zc) (hη : 0 ≤ Hη) :
    cornerE t Z (Wi*(ρ*t)) Hh Zc Hη (ρ*t) D ≤ t*(eTC Z Wi Hh Zc Hη D*t+eRC Wi Hh Zc D*ρ) := by
  have hd : (0:Rat) ≤ (D : Rat) := Rat.natCast_nonneg
  unfold cornerE eTC eRC qB
  generalize (D : Rat)=d at hd ⊢
  -- qq = d (Z + Wi ρ) ≤ qb = d (Z + Wi)
  have hq0 : 0 ≤ d*(Z+Wi*ρ) := Rat.mul_nonneg hd (by have := Rat.mul_nonneg hW hρ0; grind)
  have hqq : d*(Z+Wi*ρ) ≤ d*(Z+Wi) := by
    have := Rat.mul_le_mul_of_nonneg_left hρ1 hW
    exact Rat.mul_le_mul_of_nonneg_left (by grind) hd
  have hq2 := mul_le_mul4 _ _ _ _ hq0 hq0 hqq hqq
  have eq : (d+1)*(Zc*(2*(Hh*((d*(t*Z+Wi*(ρ*t)))*(d*(t*Z+Wi*(ρ*t)))+d*(Wi*(ρ*t)))))+
      (t*Hη+ρ*t)*(t*(Hh*(d*Z))+2*(Hh*((d*(t*Z+Wi*(ρ*t)))*(d*(t*Z+Wi*(ρ*t)))+d*(Wi*(ρ*t)))))+ρ*t*Hh)=
      t*((d+1)*(t*(2*Zc*Hh*((d*(Z+Wi*ρ))*(d*(Z+Wi*ρ)))+(Hη+ρ)*(Hh*(d*Z)+2*Hh*(t*((d*(Z+Wi*ρ))*(d*(Z+Wi*ρ)))+d*Wi*ρ)))+
        ρ*(2*Zc*Hh*(d*Wi)+Hh))) := by grind
  rw [eq]
  apply Rat.mul_le_mul_of_nonneg_left _ ht0
  generalize d*(Z+Wi*ρ)=qq at hq0 hqq hq2 ⊢
  generalize d*(Z+Wi)=qb at hqq hq2 ⊢
  -- monotone bounds
  have qq0 := Rat.mul_nonneg hq0 hq0
  have tq : t*(qq*qq) ≤ qb*qb := by
    have := Rat.mul_le_mul_of_nonneg_right ht1 qq0; grind
  have dW : d*Wi*ρ ≤ d*Wi := by
    have := Rat.mul_le_mul_of_nonneg_left hρ1 (Rat.mul_nonneg hd hW); grind
  have i1 : 0 ≤ Hh*(d*Z)+2*Hh*(t*(qq*qq)+d*Wi*ρ) := by
    have := Rat.mul_nonneg hH (Rat.mul_nonneg hd hZ)
    have := Rat.mul_nonneg hH (Rat.mul_nonneg ht0 qq0)
    have := Rat.mul_nonneg hH (Rat.mul_nonneg (Rat.mul_nonneg hd hW) hρ0)
    grind
  have i2 : Hh*(d*Z)+2*Hh*(t*(qq*qq)+d*Wi*ρ) ≤ Hh*(d*Z)+2*Hh*(qb*qb+d*Wi) := by
    have := Rat.mul_le_mul_of_nonneg_left (show t*(qq*qq)+d*Wi*ρ ≤ qb*qb+d*Wi by grind) hH
    grind
  have i3 := mul_le_mul4 _ _ _ _ (show 0 ≤ Hη+ρ by grind) i1 (show Hη+ρ ≤ Hη+1 by grind) i2
  have i4 : 2*Zc*Hh*(qq*qq) ≤ 2*Zc*Hh*(qb*qb) :=
    Rat.mul_le_mul_of_nonneg_left hq2 (by have := Rat.mul_nonneg hZc hH; grind)
  have Y0 : 0 ≤ 2*Zc*Hh*(qq*qq)+(Hη+ρ)*(Hh*(d*Z)+2*Hh*(t*(qq*qq)+d*Wi*ρ)) := by
    have := Rat.mul_nonneg (Rat.mul_nonneg hZc hH) qq0
    have := Rat.mul_nonneg (show 0 ≤ Hη+ρ by grind) i1
    grind
  have i5 := Rat.mul_le_mul_of_nonneg_left (show 2*Zc*Hh*(qq*qq)+(Hη+ρ)*(Hh*(d*Z)+2*Hh*(t*(qq*qq)+d*Wi*ρ)) ≤
    2*Zc*Hh*(qb*qb)+(Hη+1)*(Hh*(d*Z)+2*Hh*(qb*qb+d*Wi)) by grind) ht0
  have hd1 : 0 ≤ d+1 := by grind
  have i6 := Rat.mul_le_mul_of_nonneg_left
    (show t*(2*Zc*Hh*(qq*qq)+(Hη+ρ)*(Hh*(d*Z)+2*Hh*(t*(qq*qq)+d*Wi*ρ)))+ρ*(2*Zc*Hh*(d*Wi)+Hh) ≤
      t*(2*Zc*Hh*(qb*qb)+(Hη+1)*(Hh*(d*Z)+2*Hh*(qb*qb+d*Wi)))+ρ*(2*Zc*Hh*(d*Wi)+Hh) by grind) hd1
  grind

theorem remT_split (t ρ E et er Bw A0 A1 B0 B1 : Rat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (het : 0 ≤ et) (her : 0 ≤ er) (hBw : 0 ≤ Bw) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hE0 : 0 ≤ E) (hE : E ≤ t*(et*t+er*ρ)) :
    remT t E Bw A0 A1 B0 B1 ≤
      t*(t*(A1*B1+2*Bw*(et+er)*(A1+B1)+4*Bw*Bw*((et+er)*(et+er))+2*Bw*(A0+B0)*et)+ρ*(2*Bw*(A0+B0)*er)) := by
  have hε0 : 0 ≤ et*t+er*ρ := by have := Rat.mul_nonneg het ht0; have := Rat.mul_nonneg her hρ0; grind
  have hε : et*t+er*ρ ≤ et+er := by
    have := Rat.mul_le_mul_of_nonneg_left ht1 het; have := Rat.mul_le_mul_of_nonneg_left hρ1 her; grind
  generalize hε' : et*t+er*ρ=ε at hε0 hε hE
  have h2E : 2*Bw*E ≤ 2*Bw*(t*ε) := Rat.mul_le_mul_of_nonneg_left hE (by grind)
  have h2E0 : 0 ≤ 2*Bw*E := Rat.mul_nonneg (by grind) hE0
  have hA : 0 ≤ A0+t*A1 := by have := Rat.mul_nonneg ht0 hA1; grind
  have hB : 0 ≤ B0+t*B1+2*Bw*E := by have := Rat.mul_nonneg ht0 hB1; grind
  have m1 := mul_le_mul4 _ _ _ _ hA h2E0 (Rat.le_refl) h2E
  have m2 := mul_le_mul4 _ _ _ _ h2E0 hB h2E (show B0+t*B1+2*Bw*E ≤ B0+t*B1+2*Bw*(t*ε) by grind)
  unfold remT
  -- the bound in terms of ε
  have key : t*t*A1*B1+(A0+t*A1)*(2*Bw*(t*ε))+(2*Bw*(t*ε))*(B0+t*B1+2*Bw*(t*ε)) ≤
      t*(t*(A1*B1+2*Bw*(et+er)*(A1+B1)+4*Bw*Bw*((et+er)*(et+er))+2*Bw*(A0+B0)*et)+ρ*(2*Bw*(A0+B0)*er)) := by
    have e1 : t*t*A1*B1+(A0+t*A1)*(2*Bw*(t*ε))+(2*Bw*(t*ε))*(B0+t*B1+2*Bw*(t*ε))=
        t*(t*(A1*B1+2*Bw*ε*(A1+B1)+4*Bw*Bw*(ε*ε))+2*Bw*(A0+B0)*ε) := by grind
    rw [e1, ← hε']
    apply Rat.mul_le_mul_of_nonneg_left _ ht0
    have bw2 : 0 ≤ 2*Bw := by grind
    have a1 : 2*Bw*(et*t+er*ρ)*(A1+B1) ≤ 2*Bw*(et+er)*(A1+B1) := by
      rw [hε']
      exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hε bw2) (by grind)
    have a2 : 4*Bw*Bw*((et*t+er*ρ)*(et*t+er*ρ)) ≤ 4*Bw*Bw*((et+er)*(et+er)) := by
      rw [hε']
      have q := mul_le_mul4 _ _ _ _ hε0 hε0 hε hε
      have b4 : 0 ≤ 4*Bw*Bw := by have := Rat.mul_nonneg hBw hBw; grind
      exact Rat.mul_le_mul_of_nonneg_left q b4
    have a3 : 2*Bw*(A0+B0)*(et*t+er*ρ)=t*(2*Bw*(A0+B0)*et)+ρ*(2*Bw*(A0+B0)*er) := by grind
    have hAB : 0 ≤ A1*B1 := Rat.mul_nonneg hA1 hB1
    have a4 := Rat.mul_le_mul_of_nonneg_left (show A1*B1+2*Bw*(et*t+er*ρ)*(A1+B1)+4*Bw*Bw*((et*t+er*ρ)*(et*t+er*ρ)) ≤
      A1*B1+2*Bw*(et+er)*(A1+B1)+4*Bw*Bw*((et+er)*(et+er)) by grind) ht0
    grind
  grind

/-- W3's smallness conditions from the schedule rows (`t = 2^-2k`). -/
theorem small_sched (A k C : Nat) (P : Rat) (h1 : A+100 ≤ 2*k) (h2 : 296*C ≤ k) (hP0 : 0 ≤ P)
    (hP : 60*P ≤ power 100) (t : Rat) (ht : t=1/power (2*k)) :
    4*(power A*t*t)+t*t ≤ 1 ∧ 12*P*(4*(power A*t*t)+t*t) ≤ 1/power (8*C) := by
  have hq := power_pos (2*k)
  have htq : t*power (2*k)=1 := by rw [ht, Rat.div_def, Rat.one_mul]; exact Rat.inv_mul_cancel _ (by grind)
  have ht0 : 0<t := by rw [ht, Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr hq
  have hA1 := power_one_le A
  have hA := power_pos A
  have hC := power_pos (8*C)
  have hbig : power (A+8*C+100) ≤ power (2*k)*power (2*k) := by
    rw [← power_add]; exact power_mono _ _ (by omega)
  have hsmall : power (A+3) ≤ power (2*k)*power (2*k) := by
    rw [← power_add]; exact power_mono _ _ (by omega)
  rw [power_add, power_add] at hbig
  rw [power_add, show power 3=8 by decide] at hsmall
  have h100 := power_pos 100
  -- u = 2^A t², u·q² = 2^A
  have hu : power A*t*t*(power (2*k)*power (2*k))=power A := by
    have : power A*t*t*(power (2*k)*power (2*k))=power A*(t*power (2*k))*(t*power (2*k)) := by grind
    rw [this, htq]; grind
  have htt : t*t ≤ power A*t*t := by
    have := Rat.mul_le_mul_of_nonneg_right hA1 (Rat.le_of_lt (Rat.mul_pos ht0 ht0)); grind
  generalize power A*t*t=u at hu htt
  generalize power (2*k)*power (2*k)=Q at hu hbig hsmall
  have hQ : 0<Q := by
    apply Classical.byContradiction; intro hc
    have := Rat.mul_le_mul_of_nonneg_left (show Q ≤ 0 by grind) (show 0 ≤ u by
      have := Rat.mul_pos ht0 ht0; grind)
    grind
  have hu0 : 0 ≤ u := by have := Rat.mul_pos ht0 ht0; grind
  constructor
  · -- 5u ≤ 1:  u·8 ≤ 1 since 2^A·8 ≤ Q
    have : u*8*Q ≤ 1*Q := by
      have e : u*8*Q=8*(u*Q) := by grind
      rw [e, hu]; grind
    have : u*8 ≤ 1 := by
      apply Classical.byContradiction; intro hc
      have := Rat.mul_lt_mul_of_pos_right (show 1<u*8 by grind) hQ; grind
    grind
  · have hS : 12*P*(4*u+t*t) ≤ 60*P*u := by
      have := Rat.mul_le_mul_of_nonneg_left htt (show 0 ≤ 12*P by grind); grind
    have hS2 : 60*P*u ≤ power 100*u := Rat.mul_le_mul_of_nonneg_right hP hu0
    -- power 100 · u · power (8C) ≤ 1
    have hk : power 100*u*power (8*C)*Q ≤ 1*Q := by
      have e : power 100*u*power (8*C)*Q=power 100*power (8*C)*(u*Q) := by grind
      rw [e, hu]; grind
    have hk2 : power 100*u*power (8*C) ≤ 1 := by
      apply Classical.byContradiction; intro hc
      have := Rat.mul_lt_mul_of_pos_right (show 1<power 100*u*power (8*C) by grind) hQ; grind
    have hinv : (1/power (8*C))*power (8*C)=1 := by
      rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_mul_cancel _ (by grind)
    have hk3 : power 100*u ≤ 1/power (8*C) := by
      apply Classical.byContradiction; intro hc
      have := Rat.mul_lt_mul_of_pos_right (show 1/power (8*C)<power 100*u by grind) hC; grind
    grind

theorem gammaFHT_le_one (g N T : Nat) (hN : 0<N) (hT : 0<T) : GammaFHT g N T ≤ 1 := by
  have hN1 : (1:Rat) ≤ (N : Rat) := by exact_mod_cast hN
  have hT1 : (1:Rat) ≤ (T : Rat) := by exact_mod_cast hT
  have hg := power_one_le g
  have hTT : 1 ≤ (T : Rat)*(T : Rat) := by have := Rat.mul_le_mul_of_nonneg_left hT1 (by grind : (0:Rat) ≤ T); grind
  have hNT : 1 ≤ (N : Rat)*((T : Rat)*(T : Rat)) := by
    have := Rat.mul_le_mul_of_nonneg_left hTT (by grind : (0:Rat) ≤ N); grind
  have hD : 1 ≤ power g*((N : Rat)*((T : Rat)*(T : Rat))) := by
    have := Rat.mul_le_mul_of_nonneg_left hNT (by grind : (0:Rat) ≤ power g); grind
  unfold GammaFHT
  rw [Rat.div_def, Rat.one_mul]
  have hpos : 0<power g*((N : Rat)*((T : Rat)*(T : Rat))) := by grind
  have hi := Rat.mul_inv_cancel _ (show power g*((N : Rat)*((T : Rat)*(T : Rat)))≠0 by grind)
  have hi0 := Rat.inv_pos.mpr hpos
  apply Classical.byContradiction; intro hc
  have := Rat.mul_lt_mul_of_pos_left (show 1<(power g*((N : Rat)*((T : Rat)*(T : Rat))))⁻¹ by grind) hpos
  grind

theorem s2C_le (P Smin Dmin : Rat) (A : Nat) (hg : 0 ≤ g3Const P Smin Dmin) :
    s2C P Smin Dmin A ≤ 5*g3Const P Smin Dmin*power A := by
  have := power_one_le A
  have := Rat.mul_le_mul_of_nonneg_left this hg
  unfold s2C; grind

end ConvexUnfolding.SectionI.TheoremT
