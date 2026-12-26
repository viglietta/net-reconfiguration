module

public import ConvexUnfolding.Nets.Heights.FirstOrder
public import ConvexUnfolding.Nets.Heights.Transition

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# M5 (first part): `heightsAt` is affine in the reliefs; Lemma 6.5 as a diagonal-quadratic statement

Module `ConvexUnfolding.Nets.Heights.HeightsAffine`,
namespace `ConvexUnfolding.SectionI.Ext`.

Proved (no hypotheses):

* `heightsAt_add`, `heightsAt_smul`: `heightsAt` (Python `heights_at`) is jointly linear in the
  base heights and the reliefs;
* **`heightsAt_affine`**: `heightsAt Hh R v = heightsAt Hh 0 v + heightsAt 0 R v`;
* `heightsAt_congr`: only the reliefs `R j`, `j < 136`, are read;
* **`heightsAt_expand`**: `heightsAt Hh R v = heightsAt Hh 0 v + Σ_{j<136} R j · w_j v` with the
  fixed relief responses `w_j = heightsAt 0 (reliefUnit j 1)` (Corollary 6.3(a), affine part);
* **`compileRow_of_diag`** and **`diagonalForm_of_quadratic`**: Lemma 6.5 (`DiagonalForm x`) is
  equivalent to the row values at `heightsAt (refH o) R` being *some* diagonal quadratic
  `c + Σ_{j<136} a_j R_j²` in `R`; `compileRow` (Python's 273 evaluations) then recovers exactly
  `c` and the `a_j` (`diagonalForm_iff_quadratic`).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.Interface (W srcN srcT)

/-! ## 1. Linearity of the birth fold -/

/-- The fold of `heightsAt` over an arbitrary list of births with relief indices. -/
def hfold (l : List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Nat)) (H : Nat → Rat) (R : Nat → Rat) :
    Nat → Rat :=
  l.foldl (fun H p => birthStep H p.1 (R p.2)) H

theorem heightsAt_eq_hfold (Hh R : Nat → Rat) : heightsAt Hh R=hfold activeBirths.zipIdx Hh R := rfl

theorem birthStep_def' (H : Nat → Rat) (b : Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) (r : Rat) (w : Nat) :
    birthStep H b r w=if w=b.1 then b.2.2.1*H b.2.1.1+b.2.2.2.1*H b.2.1.2.1+b.2.2.2.2*H b.2.1.2.2+r else H w := rfl

theorem hfold_add : ∀ (l : List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Nat)) (H1 H2 R1 R2 : Nat → Rat),
    hfold l (fun v => H1 v+H2 v) (fun j => R1 j+R2 j)=fun v => hfold l H1 R1 v+hfold l H2 R2 v
  | [], _, _, _, _ => rfl
  | p::l, H1, H2, R1, R2 => by
    have e : birthStep (fun v => H1 v+H2 v) p.1 (R1 p.2+R2 p.2)=
        fun v => birthStep H1 p.1 (R1 p.2) v+birthStep H2 p.1 (R2 p.2) v := by
      funext w
      simp only [birthStep_def']
      split <;> grind
    show hfold l (birthStep (fun v => H1 v+H2 v) p.1 (R1 p.2+R2 p.2)) (fun j => R1 j+R2 j)=_
    rw [e]
    exact hfold_add l _ _ R1 R2

theorem hfold_smul : ∀ (l : List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Nat)) (c : Rat) (H R : Nat → Rat),
    hfold l (fun v => c*H v) (fun j => c*R j)=fun v => c*hfold l H R v
  | [], _, _, _ => rfl
  | p::l, c, H, R => by
    have e : birthStep (fun v => c*H v) p.1 (c*R p.2)=fun v => c*birthStep H p.1 (R p.2) v := by
      funext w
      simp only [birthStep_def']
      split <;> grind
    show hfold l (birthStep (fun v => c*H v) p.1 (c*R p.2)) (fun j => c*R j)=_
    rw [e]
    exact hfold_smul l c _ R

theorem hfold_congr : ∀ (l : List ((Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)) × Nat)) (H R R' : Nat → Rat),
    (∀ p, p∈l → R p.2=R' p.2) → hfold l H R=hfold l H R'
  | [], _, _, _, _ => rfl
  | p::l, H, R, R', h => by
    show hfold l (birthStep H p.1 (R p.2)) R=hfold l (birthStep H p.1 (R' p.2)) R'
    rw [h p (by simp)]
    exact hfold_congr l _ R R' (fun q hq => h q (by simp [hq]))

theorem heightsAt_add (H1 H2 R1 R2 : Nat → Rat) :
    heightsAt (fun v => H1 v+H2 v) (fun j => R1 j+R2 j)=fun v => heightsAt H1 R1 v+heightsAt H2 R2 v :=
  hfold_add _ _ _ _ _

theorem heightsAt_smul (c : Rat) (H R : Nat → Rat) :
    heightsAt (fun v => c*H v) (fun j => c*R j)=fun v => c*heightsAt H R v :=
  hfold_smul _ _ _ _

/-- **`heightsAt` is affine in the reliefs.** -/
theorem heightsAt_affine (Hh R : Nat → Rat) (v : Nat) :
    heightsAt Hh R v=heightsAt Hh reliefZero v+heightsAt reliefZero R v := by
  have := congrFun (heightsAt_add Hh reliefZero reliefZero R) v
  have e1 : (fun v => Hh v+reliefZero v)=Hh := by funext w; unfold reliefZero; grind
  have e2 : (fun j => reliefZero j+R j)=R := by funext w; unfold reliefZero; grind
  rw [e1,e2] at this
  exact this

theorem activeBirths_length : activeBirths.length=136 := by
  unfold activeBirths
  rw [List.length_map,List.length_take]
  have : 136≤SectionC.FixedGuardData.plan.length := by decide +kernel
  omega

theorem qone_pow : ∀ k : Nat, (1 : Rat)^k=1
  | 0 => rfl
  | k+1 => by rw [Rat.pow_succ,qone_pow k]; grind

/-- Only the reliefs `R j` with `j < 136` are read. -/
theorem heightsAt_congr (Hh R R' : Nat → Rat) (h : ∀ j, j<136 → R j=R' j) :
    heightsAt Hh R=heightsAt Hh R' := by
  apply hfold_congr
  intro p hp
  apply h
  have := List.mem_zipIdx hp
  rw [activeBirths_length] at this
  omega

theorem heightsAt_zero_zero : heightsAt reliefZero reliefZero=reliefZero := by
  have := heightsAt_smul 0 reliefZero reliefZero
  have e : (fun v => (0 : Rat)*reliefZero v)=reliefZero := by funext w; unfold reliefZero; grind
  rw [e] at this
  rw [this]; funext w; unfold reliefZero; grind

/-- The relief response of relief `j`: `w_j = heightsAt 0 (e_j)`. -/
def reliefResponse (j v : Nat) : Rat := heightsAt reliefZero (reliefUnit j 1) v

theorem heightsAt_zero_sum (R : Nat → Rat) : ∀ n, ∀ v,
    heightsAt reliefZero (fun i => psum n (fun j => R j*reliefUnit j 1 i)) v=psum n (fun j => R j*reliefResponse j v)
  | 0, v => by
    have e : (fun i => psum 0 (fun j => R j*reliefUnit j 1 i))=reliefZero := by
      funext i; rw [psum_zero]; rfl
    rw [e,heightsAt_zero_zero,psum_zero]; rfl
  | n+1, v => by
    have e : (fun i => psum (n+1) (fun j => R j*reliefUnit j 1 i))=
        fun i => psum n (fun j => R j*reliefUnit j 1 i)+R n*reliefUnit n 1 i := by
      funext i; rw [psum_succ]
    have ez : (fun v => reliefZero v+reliefZero v)=reliefZero := by funext w; unfold reliefZero; grind
    have hadd := congrFun (heightsAt_add reliefZero reliefZero (fun i => psum n (fun j => R j*reliefUnit j 1 i))
      (fun i => R n*reliefUnit n 1 i)) v
    rw [ez] at hadd
    have ez2 : (fun v => R n*reliefZero v)=reliefZero := by funext w; unfold reliefZero; grind
    have hs := congrFun (heightsAt_smul (R n) reliefZero (reliefUnit n 1)) v
    rw [ez2] at hs
    rw [e,hadd,heightsAt_zero_sum R n v,psum_succ,hs]; rfl

theorem rel_expand (R : Nat → Rat) (j : Nat) (hj : j<136) : R j=psum 136 (fun k => R k*reliefUnit k 1 j) := by
  have := psum_single 136 j (R j) 1 hj
  simp only [qone_pow,Rat.mul_one] at this
  rw [←this]
  apply psum_congr
  intro k _
  unfold reliefUnit
  by_cases hk : j=k
  · subst hk; simp
  · have : ¬ k=j := fun h => hk h.symm
    simp [hk,this]

/-- **Corollary 6.3(a), affine part**: `heightsAt Hh R = heightsAt Hh 0 + Σ_{j<136} R_j w_j`. -/
theorem heightsAt_expand (Hh R : Nat → Rat) (v : Nat) :
    heightsAt Hh R v=heightsAt Hh reliefZero v+psum 136 (fun j => R j*reliefResponse j v) := by
  rw [heightsAt_affine,←heightsAt_zero_sum R 136 v]
  have hc : heightsAt reliefZero R=heightsAt reliefZero (fun i => psum 136 (fun j => R j*reliefUnit j 1 i)) := by
    apply heightsAt_congr
    intro j hj
    exact rel_expand R j hj
  rw [hc]

/-! ## 2. Lemma 6.5 is "the row value is a diagonal quadratic in the reliefs" -/

theorem psum_unit_sq (a : Nat → Rat) (j : Nat) (hj : j<136) (s : Rat) :
    psum 136 (fun k => a k*reliefUnit j s k*reliefUnit j s k)=a j*s*s := by
  have := psum_single 136 j (a j*s*s) 1 hj
  simp only [qone_pow,Rat.mul_one] at this
  rw [←this]
  apply psum_congr
  intro k _
  unfold reliefUnit
  by_cases hk : k=j
  · subst hk; simp
  · simp [hk]

theorem psum_zero_sq (a : Nat → Rat) : psum 136 (fun k => a k*reliefZero k*reliefZero k)=0 := by
  have : psum 136 (fun k => a k*reliefZero k*reliefZero k)=psum 136 (fun k => (0 : Rat)*a k) := by
    apply psum_congr; intro k _; unfold reliefZero; grind
  rw [this,psum_mul]; grind

/-- If a function of the reliefs is a diagonal quadratic, Python's 273-evaluation compiler
recovers it exactly. -/
theorem compileRow_of_diag (val : (Nat → Rat) → Rat) (c : Rat) (a : Nat → Rat)
    (h : ∀ R, val R=c+psum 136 (fun j => a j*R j*R j)) (R : Nat → Rat) :
    val R=diagValue ⟨val reliefZero, (List.range 136).map fun j =>
      (val (reliefUnit j 1)+val (reliefUnit j (-1)))/2-val reliefZero⟩ 136 R := by
  unfold diagValue
  have h0 : val reliefZero=c := by rw [h,psum_zero_sq]; grind
  rw [h R]
  simp only []
  rw [h0]
  congr 1
  apply psum_congr
  intro j hj
  unfold coeffAt
  simp only []
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj]
  simp only [Option.map_some,Option.getD_some]
  rw [h,h,psum_unit_sq a j hj,psum_unit_sq a j hj]
  grind

theorem compileRow_eq (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool)
    (f g : Nat) (r : Row) : compileRow P Hh nu O N e f g r=
      ⟨rowValue P (heightsAt Hh reliefZero) nu O N e f g r, (List.range 136).map fun j =>
        (rowValue P (heightsAt Hh (reliefUnit j 1)) nu O N e f g r+
          rowValue P (heightsAt Hh (reliefUnit j (-1))) nu O N e f g r)/2-
            rowValue P (heightsAt Hh reliefZero) nu O N e f g r⟩ := rfl

/-- The quadratic form of Lemma 6.5, as a hypothesis on the row values. -/
def DiagonalQuadratic (x : W) : Prop :=
  ∀ o, Con.preliminary x=some o → ∀ e : List Bool, e.length=2697 → decode (srcN x) e=true →
    Eligible (refP o) (srcN x) e → ∀ f g r, IsRow (refP o) (srcN x) e f g r →
      ∃ c : Rat, ∃ a : Nat → Rat, ∀ R : Nat → Rat,
        rowValue (refP o) (heightsAt (refH o) R) nuC circumC (srcN x) e f g r=c+psum 136 (fun j => a j*R j*R j)

/-- **Lemma 6.5 from the diagonal-quadratic form.** -/
theorem diagonalForm_of_quadratic (x : W) (h : DiagonalQuadratic x) : DiagonalForm x := by
  intro o ho e he hd hel f g r hr R
  obtain ⟨c,a,hca⟩ := h o ho e he hd hel f g r hr
  rw [compileRow_eq]
  exact compileRow_of_diag (fun R => rowValue (refP o) (heightsAt (refH o) R) nuC circumC (srcN x) e f g r) c a hca R

/-- Conversely `DiagonalForm` gives the diagonal quadratic (with the compiled coefficients). -/
theorem quadratic_of_diagonalForm (x : W) (h : DiagonalForm x) : DiagonalQuadratic x := by
  intro o ho e he hd hel f g r hr
  exact ⟨_, fun j => coeffAt (compileRow (refP o) (refH o) nuC circumC (srcN x) e f g r) j,
    fun R => h o ho e he hd hel f g r hr R⟩

theorem diagonalForm_iff_quadratic (x : W) : DiagonalForm x ↔ DiagonalQuadratic x :=
  ⟨quadratic_of_diagonalForm x,diagonalForm_of_quadratic x⟩

end ConvexUnfolding.SectionI.Ext
