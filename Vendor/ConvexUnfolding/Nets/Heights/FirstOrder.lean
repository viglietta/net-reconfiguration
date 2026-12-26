module

public import ConvexUnfolding.Nets.Heights.RowCompiler
public import ConvexUnfolding.Nets.Heights.CurveEval

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# First-order rows: the Lean statements of ALL_MASK_BIJECTION Lemmas 6.5–6.7, and their use

Module
`ConvexUnfolding.Nets.Heights.FirstOrder`, namespace `ConvexUnfolding.SectionI.Ext`.

## Statements

All are stated on the Lean row compiler of `ConvexUnfolding.Nets.Heights.RowCompiler` (built on X's
`ConvexUnfolding.Nets.Exterior.CrossAssembly`), for the preliminary reference `o = Con.preliminary x` and every
decoded, eligible (no `.overlap` contact) exterior state `e`; `Eligible`, `IsRow` fix this.

* `DiagonalForm x` (**Lemma 6.5**): every row value is diagonal in the 136 birth reliefs,
  `rowValue … (heightsAt Hh R) … = diagValue (compileRow …) 136 R` for every `R`.
* `NoZeroRow x` (**Lemma 6.6**): every compiled row has `c ≠ 0` or some `a_j ≠ 0`.
* `TwoPasses H x` (**Lemma 6.7**): for the final reference `o' = Con.reference H x`, the contacts
  are the same and every row value of `o'` is the row value of `o` at the heights
  `heightsAt Hh (Con.relief N T (reliefParameter (H x)))` (the selected reliefs).

## Proved here (no hypothesis unless displayed)

* `nonzero_expansion`: Lemma 6.6's conclusion implies that `expand_row` is not identically zero
  (Python's "the greatest `j` with `a_j ≠ 0` contributes a unique top-degree term"), for `T ≥ 1`.
* `x1_row_gap` (**Lemma 6.8 in Lean**, conditional): if `StateRowBound` holds for all valid words
  and `DiagonalForm x`, `NoZeroRow x`, `TwoPasses coeffHeight x` hold, then every first-order row
  value of X1 on `Con.reference coeffHeight x` has absolute value `≥ 2^-J(H̄)`
  (`J = rowGapExponent`), i.e. X1 never meets an undecided zero row.

Lemmas 6.1–6.4 (curvature, holonomy, stellar transfer, packet formula) are the route to
`DiagonalForm`; their algebraic cores are in `ConvexUnfolding.Nets.Heights.Transition`. None of `DiagonalForm`,
`NoZeroRow`, `TwoPasses`, `StateRowBound` is proved.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionI.ReliefSelection (upperRelief reliefEpsilon reliefParameter)
open ConvexUnfolding.SectionB.FiniteSchedule (reliefExponent rowGapExponent bitLength)
open ConvexUnfolding.SectionC.DyadicBounds (power radius power_pos)

/-! ## 1. The statements -/

/-- The state `e` is eligible: no cross-assembly contact is an interior overlap. -/
def Eligible (P : Nat → Q2) (N : Nat) (e : List Bool) : Prop :=
  (stateContacts P N e).any (fun c => isOverlap c.2.2)=false

/-- `(f, g, r)` is an emitted contact row of the state. -/
def IsRow (P : Nat → Q2) (N : Nat) (e : List Bool) (f g : Nat) (r : Row) : Prop :=
  ∃ c, c∈stateContacts P N e ∧ c.1=f ∧ c.2.1=g ∧ r∈contactRows c.2.2

/-- **Lemma 6.5 (diagonal rows)** for the preliminary reference of `x`. -/
def DiagonalForm (x : W) : Prop :=
  ∀ o, Con.preliminary x=some o → ∀ e : List Bool, e.length=2697 → decode (srcN x) e=true →
    Eligible (refP o) (srcN x) e → ∀ f g r, IsRow (refP o) (srcN x) e f g r → ∀ R : Nat → Rat,
      rowValue (refP o) (heightsAt (refH o) R) nuC circumC (srcN x) e f g r=
        diagValue (compileRow (refP o) (refH o) nuC circumC (srcN x) e f g r) 136 R

/-- **Lemma 6.6 (no row is the zero polynomial)** for the preliminary reference of `x`. -/
def NoZeroRow (x : W) : Prop :=
  ∀ o, Con.preliminary x=some o → ∀ e : List Bool, e.length=2697 → decode (srcN x) e=true →
    Eligible (refP o) (srcN x) e → ∀ f g r, IsRow (refP o) (srcN x) e f g r →
      (compileRow (refP o) (refH o) nuC circumC (srcN x) e f g r).constant≠0 ∨
      ∃ a, a∈(compileRow (refP o) (refH o) nuC circumC (srcN x) e f g r).coefficients ∧ a≠0

/-- **Lemma 6.7 (the two passes give the same rows)**: the final reference `Con.reference H x`
has the same contacts, and its row values are those of the preliminary reference at the
selected reliefs. -/
def TwoPasses (H : W → Nat) (x : W) : Prop :=
  ∀ o o', Con.preliminary x=some o → Con.reference H x=some o' →
    ∀ e : List Bool, e.length=2697 → decode (srcN x) e=true →
      stateContacts (refP o') (srcN x) e=stateContacts (refP o) (srcN x) e ∧
      ∀ f g r, IsRow (refP o) (srcN x) e f g r →
        rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r=
          rowValue (refP o) (heightsAt (refH o) (Con.relief (srcN x) (srcT x) (reliefParameter (H x))))
            nuC circumC (srcN x) e f g r

/-! ## 2. Lemma 6.6 ⇒ the expansion is not identically zero -/

theorem exists_max_below (p : Nat → Bool) : ∀ n, (∃ j, j<n ∧ p j=true) →
    ∃ j, j<n ∧ p j=true ∧ ∀ i, j<i → i<n → p i=false
  | 0, ⟨j,hj,_⟩ => absurd hj (Nat.not_lt_zero j)
  | n+1, h => by
    by_cases hn : p n=true
    · exact ⟨n,by omega,hn,fun i h1 h2 => by omega⟩
    · have h' : ∃ j, j<n ∧ p j=true := by
        obtain ⟨j,hj,hpj⟩ := h
        exact ⟨j,by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|h
          · exact h
          · subst h; exact absurd hpj hn,hpj⟩
      obtain ⟨j,hj,hpj,hmax⟩ := exists_max_below p n h'
      refine ⟨j,by omega,hpj,fun i h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h|h
      · exact hmax i h1 h
      · subst h; simpa using hn

theorem qmul_ne_zero {a b : Rat} (ha : a≠0) (hb : b≠0) : a*b≠0 := by
  intro h; apply hb
  have : a⁻¹*(a*b)=b := by rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ ha,Rat.one_mul]
  rw [← this,h,Rat.mul_zero]

theorem qsum_zeros (L : List Nat) (f : Nat → Rat) (h : ∀ j, j∈L → f j=0) : qsum (L.map f)=0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons,qsum,List.foldr_cons] at ih ⊢
    rw [ih (fun j hj => h j (by simp [hj])),h a (by simp)]; grind

theorem scale_ne_zero (N T : Nat) (hT : 1≤T) : scale N T≠0 := by
  have hu : 0<upperRelief T := by
    unfold upperRelief
    have : (0:Rat)<power 768*(T:Rat) := Rat.mul_pos (power_pos 768) (by exact_mod_cast (show 0<T by omega))
    exact SectionC.CircuitBounds.inverse_positive _ this
  have he : 0<reliefEpsilon N T := by
    unfold reliefEpsilon
    have hD : 1≤(N+1)^4*T^4 := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hDq : (0:Rat)<(((N+1)^4*T^4 : Nat):Rat) := by exact_mod_cast hD
    exact SectionC.CircuitBounds.inverse_positive _ (Rat.mul_pos (power_pos 100000) hDq)
  unfold scale
  have := Rat.mul_pos hu he
  grind

/-- **Lemma 6.6's conclusion makes `expand_row` nonzero.** For a row with exactly `m` coefficients
and a nonzero scale: if `c ≠ 0` or some `a_j ≠ 0`, some expanded coefficient is nonzero. -/
theorem nonzero_expansion (r : DiagRow) (base : List Rat) (d : Rat) (hd : d≠0)
    (hlen : r.coefficients.length=base.length)
    (h : r.constant≠0 ∨ ∃ a, a∈r.coefficients ∧ a≠0) :
    ∃ q, q∈expandRow r base d ∧ q≠0 := by
  by_cases ha : ∃ a, a∈r.coefficients ∧ a≠0
  · -- the greatest j with a_j ≠ 0 gives the coefficient a_j d^2 of t^(2j+2)
    have hex : ∃ j, j<base.length ∧ (decide (coeffAt r j≠0))=true := by
      obtain ⟨a,ha,ha0⟩ := ha
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem ha
      refine ⟨j,by omega,?_⟩
      unfold coeffAt
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,ha0]
    obtain ⟨j,hj,hpj,hmax⟩ := exists_max_below _ _ hex
    have hj0 : coeffAt r j≠0 := by simpa using hpj
    refine ⟨expandCoeff r base d (2*j+2),?_,?_⟩
    · unfold expandRow; exact List.mem_map.mpr ⟨2*j+2,List.mem_range.mpr (by omega),rfl⟩
    · unfold expandCoeff
      have hlin : (if 1≤2*j+2 ∧ 2*j+2≤base.length then 2*coeffAt r (2*j+2-1)*baseAt base (2*j+2-1)*d else 0)=0 := by
        split
        · have hz : coeffAt r (2*j+1)=0 := by
            have := hmax (2*j+1) (by omega) (by omega)
            simpa using this
          have : 2*j+2-1=2*j+1 := by omega
          rw [this,hz]; grind
        · rfl
      rw [ite_eq_right (by omega),hlin,ite_eq_left (by omega)]
      have : (2*j+2)/2-1=j := by omega
      rw [this]
      intro hc
      have h1 : coeffAt r j*d*d=0 := by grind
      have h2 : coeffAt r j*d≠0 := qmul_ne_zero hj0 hd
      exact qmul_ne_zero h2 hd h1
  · have hc : r.constant≠0 := by
      rcases h with h|h
      · exact h
      · exact absurd h ha
    refine ⟨expandCoeff r base d 0,?_,?_⟩
    · unfold expandRow; exact List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩
    · unfold expandCoeff constantTerm
      rw [ite_eq_left rfl,ite_eq_right (by omega),ite_eq_right (by omega)]
      have hz : qsum ((List.range base.length).map fun j => coeffAt r j*baseAt base j*baseAt base j)=0 := by
        apply qsum_zeros
        intro j hj
        have : coeffAt r j=0 := by
          unfold coeffAt
          cases hq : r.coefficients[j]? with
          | none => simp [List.getD_eq_getElem?_getD,hq]
          | some a =>
            simp only [List.getD_eq_getElem?_getD,hq,Option.getD_some]
            apply Classical.byContradiction
            intro hne
            exact ha ⟨a,List.mem_of_getElem? hq,hne⟩
        rw [this]; grind
      rw [hz]; grind

theorem compileRow_length (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat)
    (e : List Bool) (f g : Nat) (r : Row) :
    (compileRow P Hh nu O N e f g r).coefficients.length=136 := by
  unfold compileRow; simp

/-! ## 3. Lemma 6.8 in Lean (conditional): X1 never meets a zero row -/

theorem isRow_mem_stateRows (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat)
    (e : List Bool) (hel : Eligible P N e) (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    compileRow P Hh nu O N e f g r∈stateRows P Hh nu O N e := by
  unfold stateRows
  unfold Eligible at hel
  simp only [hel]
  obtain ⟨c,hc,rfl,rfl,hrc⟩ := hr
  simp only [Bool.false_eq_true,↓reduceIte,List.mem_flatMap,List.mem_map]
  exact ⟨c,hc,r,hrc,rfl⟩

/-- **X1 row gap at `H̄`** (ALL_MASK_BIJECTION Lemma 6.8, Lean form, conditional on the four
named hypotheses). -/
theorem x1_row_gap (hS : ∀ x src, BinarySource.parse x=some src → StateRowBound x)
    (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (hD : DiagonalForm x) (hZ : NoZeroRow x) (h7 : TwoPasses coeffHeight x)
    (o o' : SectionD.BinarySourceAssembly.Output) (ho : Con.preliminary x=some o)
    (ho' : Con.reference coeffHeight x=some o')
    (e : List Bool) (he : e.length=2697) (hd : decode (srcN x) e=true) (hel : Eligible (refP o) (srcN x) e)
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r) :
    radius (rowGapExponent (coeffHeight x))≤rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r ∨
      rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r≤-radius (rowGapExponent (coeffHeight x)) := by
  rw [(h7 o o' ho ho' e he hd).2 f g r hr,hD o ho e he hd hel f g r hr]
  have hmem := isRow_mem_stateRows (refP o) (refH o) nuC circumC (srcN x) e hel f g r hr
  have hlib := hS x src hx o ho e he hd
  have hT : 1≤srcT x := by
    have := ReliefSelection.sourceT_pos src hx
    rw [Interface.srcT_of_parse hx]; exact this
  apply row_gap_at _ _ _ _ _ (Nat.le_refl _)
  · intro q hq
    exact height_mono (expanded_height_closed _ _ _ hlib _ hmem q hq) (closedHeight_le_coeffHeight hx)
  · apply nonzero_expansion _ _ _ (scale_ne_zero _ _ hT)
    · rw [compileRow_length,baseReliefs_length]
    · exact hZ o ho e he hd hel f g r hr

end ConvexUnfolding.SectionI.Ext
