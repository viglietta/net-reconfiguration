module

public import ConvexUnfolding.Nets.Heights.Monotone
public import ConvexUnfolding.Nets.Heights.ReliefSelection

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The expanded row is the exact restriction to the relief curve; the row gap at `H̄`

Module `ConvexUnfolding.Nets.Heights.CurveEval`,
namespace `ConvexUnfolding.SectionI.Ext`.

Proved, with no hypothesis:

* `expandRow_eval`: for every row and every `t`,
  `evalPoly (expandRow r base d) t = c + Σ_{j<m} a_j (R0_j + d t^(j+1))^2`
  (Python `expand_row` is the exact coefficient list of the row on the curve
  `R_j = R0_j + d t^j`, `j = 1..m`).
* `relief_curve`: the frozen relief rule at parameter `ξ` lies on that curve:
  `Con.relief N T ξ j = baseReliefs[j] + scale N T · ξ^(j+1)` for `j < 136`.
* `diagValue_selected`: hence the diagonal row value at the selected reliefs
  `Con.relief N T (1/2^(2H+12))` equals the expanded polynomial at `t = 2^-(2H+12)`.
* `row_gap_at`: if every expanded coefficient has `Height H` and the expansion is not
  identically zero, then at the selected reliefs for any `H' ≥ H` the diagonal value is
  `≥ 2^-J(H')` or `≤ -2^-J(H')`, `J = rowGapExponent` (ALL_MASK_BIJECTION Lemma 6.8, Python
  `select_reliefs`), with the sign of the first nonzero coefficient.
* `row_gap_coeffHeight`: the instance `H' = coeffHeight x` for the rows of any stream satisfying
  `RowLibraryBound` (the interface `Ext.coeffHeight`, as CON's `reference` uses it).

What is **not** proved here: that the production contact rows are diagonal
(`P(R) = c + Σ a_j R_j^2`, ALL_MASK_BIJECTION Lemma 6.5) — `diagValue` is the diagonal form
of a `DiagRow`, not X's `rowValue`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionI.ReliefSelection (upperRelief reliefEpsilon reliefParameter)
open ConvexUnfolding.SectionB.FiniteSchedule (reliefExponent rowGapExponent)
open ConvexUnfolding.SectionC.DyadicBounds (power radius)
open ConvexUnfolding.SectionC.FixedGuardConstruction (literalReliefs)
open ConvexUnfolding.SectionC.FixedGuardData (templateReliefs)

attribute [local simp] Rat.zero_add Rat.add_zero Rat.mul_zero Rat.zero_mul Rat.mul_one Rat.one_mul

/-! ## 1. Finite sums -/

/-- `Σ_{k<n} f k`. -/
def psum (n : Nat) (f : Nat → Rat) : Rat := qsum ((List.range n).map f)

theorem psum_zero (f : Nat → Rat) : psum 0 f=0 := rfl

theorem qsum_append (a b : List Rat) : qsum (a++b)=qsum a+qsum b := by
  induction a with
  | nil => simp [qsum]
  | cons x a ih => simp only [qsum,List.cons_append,List.foldr_cons] at ih ⊢; rw [ih]; grind

theorem psum_succ (n : Nat) (f : Nat → Rat) : psum (n+1) f=psum n f+f n := by
  unfold psum; rw [List.range_succ,List.map_append,qsum_append]; simp [qsum]

theorem psum_add (n : Nat) (f g : Nat → Rat) : psum n (fun k => f k+g k)=psum n f+psum n g := by
  induction n with
  | zero => simp [psum_zero]
  | succ n ih => rw [psum_succ,psum_succ,psum_succ,ih]; grind

theorem psum_congr (n : Nat) (f g : Nat → Rat) (h : ∀ k, k<n → f k=g k) : psum n f=psum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [psum_succ,psum_succ,ih (fun k hk => h k (by omega)),h n (by omega)]

theorem psum_single (n K : Nat) (v t : Rat) (hK : K<n) :
    psum n (fun k => (if k=K then v else 0)*t^k)=v*t^K := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [psum_succ]
    by_cases hn : K=n
    · subst hn
      have : psum K (fun k => (if k=K then v else 0)*t^k)=0 := by
        have := psum_congr K (fun k => (if k=K then v else 0)*t^k) (fun _ => 0)
          (fun k hk => by rw [ite_eq_right (by omega)]; grind)
        rw [this]; clear this
        induction K with
        | zero => rfl
        | succ K ih2 => rw [psum_succ]; grind
      rw [this]; simp
    · rw [ih (by omega),ite_eq_right (fun h => hn h.symm)]; grind

theorem psum_mul (n : Nat) (c : Rat) (f : Nat → Rat) : psum n (fun k => c*f k)=c*psum n f := by
  induction n with
  | zero => simp [psum_zero]
  | succ n ih => rw [psum_succ,psum_succ,ih]; grind

/-- Horner evaluation of a mapped range is the power sum. -/
theorem evalPoly_range (f : Nat → Rat) (t : Rat) : ∀ n,
    evalPoly ((List.range n).map f) t=psum n (fun k => f k*t^k)
  | 0 => rfl
  | n+1 => by
    -- evalPoly (l ++ [x]) t = evalPoly l t + x * t^(length l)
    have app : ∀ (l : List Rat) (x : Rat), evalPoly (l++[x]) t=evalPoly l t+x*t^l.length := by
      intro l x
      induction l with
      | nil => simp [evalPoly]
      | cons y l ih =>
        simp only [evalPoly,List.cons_append,List.foldr_cons,List.length_cons] at ih ⊢
        rw [ih,Rat.pow_succ]; grind
    rw [List.range_succ,List.map_append,List.map_singleton,app,evalPoly_range f t n,psum_succ]
    simp

/-! ## 2. `expand_row` on the curve -/

theorem constantTerm_eq (r : DiagRow) (base : List Rat) :
    constantTerm r base=r.constant+psum base.length (fun j => coeffAt r j*baseAt base j*baseAt base j) :=
  rfl

/-- The linear pieces `Σ_{j<m}` reindexed from `k = j+1`. -/
theorem psum_linear (m n : Nat) (g : Nat → Rat) (t : Rat) (hn : m<n) :
    psum n (fun k => (if 1≤k ∧ k≤m then g (k-1) else 0)*t^k)=psum m (fun j => g j*t^(j+1)) := by
  induction m with
  | zero => rw [psum_zero]; induction n with
    | zero => rfl
    | succ n ih => rw [psum_succ]; by_cases h0 : 0<n
                   · rw [ih h0,ite_eq_right (by omega)]; simp
                   · have : n=0 := by omega
                     subst this; simp [psum_zero]
  | succ m ih =>
    have split : ∀ k, (if 1≤k ∧ k≤m+1 then g (k-1) else 0)*t^k=
        (if 1≤k ∧ k≤m then g (k-1) else 0)*t^k+(if k=m+1 then g m else 0)*t^k := by
      intro k
      by_cases h1 : k=m+1
      · subst h1; rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left rfl]; simp
      · by_cases h2 : 1≤k ∧ k≤m
        · rw [ite_eq_left (by omega),ite_eq_left h2,ite_eq_right h1]; grind
        · rw [ite_eq_right (by omega),ite_eq_right h2,ite_eq_right h1]; grind
    rw [psum_congr n _ _ (fun k _ => split k),psum_add,ih (by omega),psum_single n (m+1) _ _ hn,psum_succ]

/-- The quadratic pieces `Σ_{j<m}` reindexed from `k = 2j+2`. -/
theorem psum_quadratic (m n : Nat) (h : Nat → Rat) (t : Rat) (hn : 2*m<n) :
    psum n (fun k => (if k%2=0 ∧ 2≤k ∧ k≤2*m then h (k/2-1) else 0)*t^k)=
      psum m (fun j => h j*t^(2*j+2)) := by
  induction m with
  | zero =>
    rw [psum_zero]
    have := psum_congr n (fun k => (if k%2=0 ∧ 2≤k ∧ k≤2*0 then h (k/2-1) else 0)*t^k) (fun _ => 0)
      (fun k _ => by rw [ite_eq_right (by omega)]; grind)
    rw [this]; clear this
    induction n with
    | zero => rfl
    | succ n ih => rw [psum_succ]; by_cases h0 : 0<n
                   · rw [ih h0]; grind
                   · have : n=0 := by omega
                     subst this; simp [psum_zero]
  | succ m ih =>
    have split : ∀ k, (if k%2=0 ∧ 2≤k ∧ k≤2*(m+1) then h (k/2-1) else 0)*t^k=
        (if k%2=0 ∧ 2≤k ∧ k≤2*m then h (k/2-1) else 0)*t^k+(if k=2*m+2 then h m else 0)*t^k := by
      intro k
      by_cases h1 : k=2*m+2
      · subst h1
        rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left rfl]
        have : (2*m+2)/2-1=m := by omega
        rw [this]; simp
      · by_cases h2 : k%2=0 ∧ 2≤k ∧ k≤2*m
        · rw [ite_eq_left (by omega),ite_eq_left h2,ite_eq_right h1]; grind
        · rw [ite_eq_right (by omega),ite_eq_right h2,ite_eq_right h1]; grind
    rw [psum_congr n _ _ (fun k _ => split k),psum_add,ih (by omega),psum_single n (2*m+2) _ _ (by omega),
      psum_succ]

theorem qpow_add (t : Rat) (a : Nat) : ∀ b, t^(a+b)=t^a*t^b
  | 0 => by simp [Rat.pow_zero]
  | b+1 => by rw [← Nat.add_assoc,Rat.pow_succ,Rat.pow_succ,qpow_add t a b]; grind

/-- The diagonal row value `c + Σ_{j<m} a_j R_j^2` at reliefs `R`. -/
def diagValue (r : DiagRow) (m : Nat) (R : Nat → Rat) : Rat :=
  r.constant+psum m (fun j => coeffAt r j*R j*R j)

/-- **`expand_row` is exact on the curve** `R_j = R0_j + d t^(j+1)`. -/
theorem expandRow_eval (r : DiagRow) (base : List Rat) (d t : Rat) :
    evalPoly (expandRow r base d) t=diagValue r base.length (fun j => baseAt base j+d*t^(j+1)) := by
  unfold expandRow diagValue
  rw [evalPoly_range]
  unfold expandCoeff
  have e : ∀ k, ((if k=0 then constantTerm r base else 0)+
      (if 1≤k ∧ k≤base.length then 2*coeffAt r (k-1)*baseAt base (k-1)*d else 0)+
      (if k%2=0 ∧ 2≤k ∧ k≤2*base.length then coeffAt r (k/2-1)*d*d else 0))*t^k=
      (if k=0 then constantTerm r base else 0)*t^k+
      ((if 1≤k ∧ k≤base.length then 2*coeffAt r (k-1)*baseAt base (k-1)*d else 0)*t^k+
      (if k%2=0 ∧ 2≤k ∧ k≤2*base.length then coeffAt r (k/2-1)*d*d else 0)*t^k) := by
    intro k; grind
  rw [psum_congr _ _ _ (fun k _ => e k),psum_add,psum_add,psum_single _ 0 _ _ (by omega),
    psum_linear base.length _ (fun j => 2*coeffAt r j*baseAt base j*d) t (by omega),
    psum_quadratic base.length _ (fun j => coeffAt r j*d*d) t (by omega),constantTerm_eq]
  rw [Rat.pow_zero,Rat.mul_one,Rat.add_assoc]
  congr 1
  rw [← psum_add,← psum_add]
  apply psum_congr
  intro j _
  have : t^(2*j+2)=t^(j+1)*t^(j+1) := by
    rw [show 2*j+2=(j+1)+(j+1) by omega,qpow_add]
  rw [this]; grind

/-! ## 3. The selected reliefs lie on the curve -/

theorem baseReliefs_getD (N T j : Nat) (hj : j<136) :
    baseAt (baseReliefs N T) j=Con.relief N T 0 j := by
  unfold baseAt baseReliefs
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj]
  rfl

theorem baseReliefs_length (N T : Nat) : (baseReliefs N T).length=136 := by
  unfold baseReliefs; simp

/-- The frozen relief rule at parameter `ξ` is the curve point `R0_j + scale·ξ^(j+1)`. -/
theorem relief_curve (N T j : Nat) (hj : j<136) (xi : Rat) :
    Con.relief N T xi j=baseAt (baseReliefs N T) j+scale N T*xi^(j+1) := by
  rw [baseReliefs_getD N T j hj]
  unfold scale
  delta Con.relief literalReliefs
  have h1 : j<884 := by omega
  have h2 : j/68<4 := by omega
  have h3 : j/68<2 := by omega
  have hz : (0:Rat)^(j+1)=0 := by rw [Rat.pow_succ,Rat.mul_zero]
  simp only [h1,h2,h3,↓reduceIte,hz,Rat.mul_zero,Rat.add_zero]
  grind

/-- The diagonal value at the selected reliefs equals the expanded polynomial at `t = ξ`. -/
theorem diagValue_selected (r : DiagRow) (N T : Nat) (xi : Rat) :
    diagValue r 136 (Con.relief N T xi)=evalPoly (expandRow r (baseReliefs N T) (scale N T)) xi := by
  rw [expandRow_eval,baseReliefs_length]
  unfold diagValue
  congr 1
  apply psum_congr
  intro j hj
  rw [relief_curve N T j hj xi]

/-! ## 4. The row gap at any `H' ≥ H` -/

theorem exists_lead (p : List Rat) (h : ∃ q, q∈p ∧ q≠0) :
    ∃ d c l, p=List.replicate d 0++c::l ∧ c≠0 := by
  induction p with
  | nil => obtain ⟨q,hq,_⟩ := h; simp at hq
  | cons a p ih =>
    by_cases ha : a=0
    · subst ha
      have h' : ∃ q, q∈p ∧ q≠0 := by
        obtain ⟨q,hq,hq0⟩ := h
        rcases List.mem_cons.mp hq with rfl|hq
        · exact absurd rfl hq0
        · exact ⟨q,hq,hq0⟩
      obtain ⟨d,c,l,rfl,hc⟩ := ih h'
      exact ⟨d+1,c,l,by simp [List.replicate_succ],hc⟩
    · exact ⟨0,a,p,by simp,ha⟩

/-- **The row gap** (ALL_MASK_BIJECTION Lemma 6.8 with `H'` in place of the Python `H`). -/
theorem row_gap_at (r : DiagRow) (N T H H' : Nat) (hHH : H≤H')
    (hH : ∀ q, q∈expandRow r (baseReliefs N T) (scale N T) → Height H q)
    (hnz : ∃ q, q∈expandRow r (baseReliefs N T) (scale N T) ∧ q≠0) :
    radius (rowGapExponent H')≤diagValue r 136 (Con.relief N T (reliefParameter H')) ∨
      diagValue r 136 (Con.relief N T (reliefParameter H'))≤-radius (rowGapExponent H') := by
  have hxi : reliefParameter H'=radius (reliefExponent H') := rfl
  rw [diagValue_selected,hxi]
  obtain ⟨d,c,l,hp,hc⟩ := exists_lead _ hnz
  have hlen : (expandRow r (baseReliefs N T) (scale N T)).length=273 := by
    unfold expandRow; rw [baseReliefs_length]; simp
  have hd : d≤272 := by
    rw [hp] at hlen; simp at hlen; omega
  have hcH : Height H c := hH c (by rw [hp]; simp)
  have hlH : ∀ q, q∈l → Height H q := fun q hq => hH q (by rw [hp]; simp [hq])
  have gap := selector_gap hHH d hd
  rw [hp]
  by_cases hpos : 0<c
  · left; exact Rat.le_trans gap (selector_pos hHH d c l hcH hlH hpos)
  · right
    have hneg : c<0 := by grind
    have := selector_neg hHH d c l hcH hlH hneg
    grind

/-- **The row gap at `coeffHeight`** for every row of a stream satisfying `RowLibraryBound`:
the instance consumed by Theorem B / FIB (selected reliefs of `Con.reference coeffHeight`). -/
theorem row_gap_coeffHeight (rows : W → List DiagRow)
    (hrows : ∀ x src, BinarySource.parse x=some src → RowLibraryBound (srcT x) (rows x)) :
    ∀ x src, BinarySource.parse x=some src → ∀ r, r∈rows x →
      (∃ q, q∈expandRow r (baseReliefs (srcN x) (srcT x)) (scale (srcN x) (srcT x)) ∧ q≠0) →
      radius (rowGapExponent (coeffHeight x))≤
          diagValue r 136 (Con.relief (srcN x) (srcT x) (reliefParameter (coeffHeight x))) ∨
        diagValue r 136 (Con.relief (srcN x) (srcT x) (reliefParameter (coeffHeight x)))≤
          -radius (rowGapExponent (coeffHeight x)) := by
  intro x src h r hr hnz
  exact row_gap_at r _ _ _ _ (Nat.le_refl _)
    (expanded_coefficient_height rows hrows x src h r hr) hnz

end ConvexUnfolding.SectionI.Ext
