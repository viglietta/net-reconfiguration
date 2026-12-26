module

public import ConvexUnfolding.Nets.Heights.HeightsAffine
public import ConvexUnfolding.Nets.Heights.Propagation
public import ConvexUnfolding.Nets.Heights.Bridges

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# M4a: every row value is quadratic in the reliefs; Lemma 6.5 ⟺ no linear and no cross terms

Module `ConvexUnfolding.Nets.Heights.Quadratic`,
namespace `ConvexUnfolding.SectionI.Ext`.

`QuadR V` says that `V : (Nat → Rat) → Rat` is a polynomial of degree `≤ 2` in the 136 reliefs
`R 0, …, R 135`: `V R = c + Σ_j b_j R_j + Σ_i Σ_j m_ij R_i R_j`.

Proved (no hypotheses beyond those displayed):
* closure of `LinR`/`QuadR` under sums, scalar multiples and (for `LinR`) products;
* `propagate_uni`: for heights affine in the reliefs, X's `propagate` has a relief-independent
  control flow (stack, set pattern) and every propagated field is quadratic in the reliefs;
* **`rowValue_quad`**: for every point map, base heights, state and row, the X1 row value
  `rowValue P (heightsAt Hh R) …` is a polynomial of degree `≤ 2` in the reliefs;
* `diag_of_quadR`: such a polynomial with `V(e_j) = V(-e_j)` (no linear term) and
  `V(e_i+e_j) + V(0) = V(e_i) + V(e_j)` for `i ≠ j` (no cross term) is a diagonal quadratic;
* **`diagonalForm_iff_noCross`**: Lemma 6.5 (`DiagonalForm x`) is equivalent to `NoCrossTerms x`,
  the conjunction of these finitely many identities (per eligible state and row) for the
  preliminary reference; `x1_row_gap_nc` is Lemma 6.8 with `DiagonalForm` replaced by
  `NoCrossTerms`.

It is the geometric content of AMB Lemma 6.4 (packet
formula: a row sees the base heights and the reliefs only through the vertex curvatures, which
have no cross terms by the hat-function supports, `ConvexUnfolding.Nets.Heights.Curvature`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength rowGapExponent)
open ConvexUnfolding.SectionC.DyadicBounds (radius)

/-! ## 1. Finite sums -/

theorem psum_add' (n : Nat) (f g h : Nat → Rat) (H : ∀ k, h k=f k+g k) : psum n h=psum n f+psum n g := by
  rw [show h=(fun k => f k+g k) from funext H]; exact psum_add n f g

theorem psum_smul' (n : Nat) (c : Rat) (f h : Nat → Rat) (H : ∀ k, h k=c*f k) : psum n h=c*psum n f := by
  rw [show h=(fun k => c*f k) from funext H]; exact psum_mul n c f

theorem psum_zero' (n : Nat) (f : Nat → Rat) (h : ∀ k, k<n → f k=0) : psum n f=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [psum_succ,ih (fun k hk => h k (by omega)),h n (by omega)]; grind

theorem psum_eq_single (n i : Nat) (f : Nat → Rat) (hi : i<n) (h : ∀ k, k<n → k≠i → f k=0) : psum n f=f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [psum_succ]
    by_cases hn : i=n
    · subst hn
      rw [psum_zero' i f (fun k hk => h k (by omega) (by omega))]; grind
    · rw [ih (by omega) (fun k hk hk' => h k (by omega) hk'),h n (by omega) (fun e => hn e.symm)]; grind

theorem psum_eq_pair (n i j : Nat) (f : Nat → Rat) (hi : i<n) (hj : j<n) (hij : i≠j)
    (h : ∀ k, k<n → k≠i → k≠j → f k=0) : psum n f=f i+f j := by
  rw [psum_add' n (fun k => if k=i then f k else 0) (fun k => if k=i then 0 else f k) f (fun k => by split <;> grind)]
  rw [psum_eq_single n i _ hi (fun k _ hk => by simp [hk]),psum_eq_single n j _ hj (fun k hk hkj => by
    by_cases hki : k=i
    · simp [hki]
    · simp only [hki,↓reduceIte]; exact h k hk hki hkj)]
  simp only [↓reduceIte,Ne.symm hij]

theorem psum_comm (n m : Nat) (F : Nat → Nat → Rat) :
    psum n (fun i => psum m (fun j => F i j))=psum m (fun j => psum n (fun i => F i j)) := by
  induction n with
  | zero => rw [psum_zero' m _ (fun k _ => psum_zero _)]; rfl
  | succ n ih =>
    rw [psum_succ,ih,psum_add' m (fun j => psum n (fun i => F i j)) (fun j => F n j) _ (fun k => psum_succ n _)]

theorem psum_mul_psum (n : Nat) (f g : Nat → Rat) :
    psum n f*psum n g=psum n (fun i => psum n (fun j => f i*g j)) := by
  calc psum n f*psum n g=psum n g*psum n f := Rat.mul_comm _ _
    _=psum n (fun i => psum n g*f i) := (psum_mul n _ f).symm
    _=psum n (fun i => psum n (fun j => f i*g j)) :=
      psum_congr n _ _ (fun i _ => by rw [Rat.mul_comm,←psum_mul])

/-! ## 2. Affine and quadratic functions of the 136 reliefs -/

/-- `F` is affine in the reliefs `R 0, …, R 135`. -/
def LinR (F : (Nat → Rat) → Rat) : Prop :=
  ∃ c : Rat, ∃ b : Nat → Rat, ∀ R, F R=c+psum 136 (fun j => b j*R j)

/-- `F` is a polynomial of degree `≤ 2` in the reliefs `R 0, …, R 135`. -/
def QuadR (F : (Nat → Rat) → Rat) : Prop :=
  ∃ c : Rat, ∃ b : Nat → Rat, ∃ m : Nat → Nat → Rat, ∀ R,
    F R=c+psum 136 (fun j => b j*R j)+psum 136 (fun i => psum 136 (fun j => m i j*R i*R j))

theorem linR_const (c : Rat) : LinR (fun _ => c) :=
  ⟨c,fun _ => 0,fun R => by rw [psum_zero' 136 _ (fun k _ => by grind)]; grind⟩

theorem linR_add {F G : (Nat → Rat) → Rat} (hF : LinR F) (hG : LinR G) : LinR (fun R => F R+G R) := by
  obtain ⟨c1,b1,h1⟩ := hF; obtain ⟨c2,b2,h2⟩ := hG
  exact ⟨c1+c2,fun j => b1 j+b2 j,fun R => by
    simp only []
    rw [h1,h2,psum_add' 136 (fun j => b1 j*R j) (fun j => b2 j*R j) (fun j => (b1 j+b2 j)*R j) (fun k => by grind)]; grind⟩

theorem linR_smul (c : Rat) {F : (Nat → Rat) → Rat} (hF : LinR F) : LinR (fun R => c*F R) := by
  obtain ⟨c1,b1,h1⟩ := hF
  exact ⟨c*c1,fun j => c*b1 j,fun R => by
    simp only []
    rw [h1,psum_smul' 136 c (fun j => b1 j*R j) (fun j => c*b1 j*R j) (fun k => by grind)]; grind⟩

theorem linR_congr {F G : (Nat → Rat) → Rat} (hF : LinR F) (h : ∀ R, G R=F R) : LinR G := by
  rw [show G=F from funext h]; exact hF

theorem linR_sub {F G : (Nat → Rat) → Rat} (hF : LinR F) (hG : LinR G) : LinR (fun R => F R-G R) :=
  linR_congr (linR_add hF (linR_smul (-1) hG)) (fun R => by grind)

theorem quadR_congr {F G : (Nat → Rat) → Rat} (hF : QuadR F) (h : ∀ R, G R=F R) : QuadR G := by
  rw [show G=F from funext h]; exact hF

theorem quadR_add {F G : (Nat → Rat) → Rat} (hF : QuadR F) (hG : QuadR G) : QuadR (fun R => F R+G R) := by
  obtain ⟨c1,b1,m1,h1⟩ := hF; obtain ⟨c2,b2,m2,h2⟩ := hG
  refine ⟨c1+c2,fun j => b1 j+b2 j,fun i j => m1 i j+m2 i j,fun R => ?_⟩
  simp only []
  rw [h1,h2,psum_add' 136 (fun j => b1 j*R j) (fun j => b2 j*R j) (fun j => (b1 j+b2 j)*R j) (fun k => by grind),
    psum_add' 136 (fun i => psum 136 (fun j => m1 i j*R i*R j)) (fun i => psum 136 (fun j => m2 i j*R i*R j))
      (fun i => psum 136 (fun j => (m1 i j+m2 i j)*R i*R j))
      (fun i => psum_add' 136 _ _ _ (fun k => by grind))]
  grind

theorem quadR_smul (c : Rat) {F : (Nat → Rat) → Rat} (hF : QuadR F) : QuadR (fun R => c*F R) := by
  obtain ⟨c1,b1,m1,h1⟩ := hF
  refine ⟨c*c1,fun j => c*b1 j,fun i j => c*m1 i j,fun R => ?_⟩
  simp only []
  rw [h1,psum_smul' 136 c (fun j => b1 j*R j) (fun j => c*b1 j*R j) (fun k => by grind),
    psum_smul' 136 c (fun i => psum 136 (fun j => m1 i j*R i*R j)) (fun i => psum 136 (fun j => c*m1 i j*R i*R j))
      (fun i => psum_smul' 136 c _ _ (fun k => by grind))]
  grind

theorem quadR_sub {F G : (Nat → Rat) → Rat} (hF : QuadR F) (hG : QuadR G) : QuadR (fun R => F R-G R) :=
  quadR_congr (quadR_add hF (quadR_smul (-1) hG)) (fun R => by grind)

theorem quadR_of_linR {F : (Nat → Rat) → Rat} (hF : LinR F) : QuadR F := by
  obtain ⟨c1,b1,h1⟩ := hF
  exact ⟨c1,b1,fun _ _ => 0,fun R => by
    rw [h1,psum_zero' 136 (fun i => psum 136 (fun j => (0:Rat)*R i*R j))
      (fun i _ => psum_zero' 136 _ (fun k _ => by grind))]; grind⟩

theorem quadR_mul {F G : (Nat → Rat) → Rat} (hF : LinR F) (hG : LinR G) : QuadR (fun R => F R*G R) := by
  obtain ⟨c1,b1,h1⟩ := hF; obtain ⟨c2,b2,h2⟩ := hG
  refine ⟨c1*c2,fun j => c1*b2 j+c2*b1 j,fun i j => b1 i*b2 j,fun R => ?_⟩
  simp only []
  rw [h1,h2]
  have e1 := psum_mul_psum 136 (fun j => b1 j*R j) (fun j => b2 j*R j)
  have e2 : psum 136 (fun i => psum 136 (fun j => b1 i*b2 j*R i*R j))=
      psum 136 (fun i => psum 136 (fun j => b1 i*R i*(b2 j*R j))) :=
    psum_congr 136 _ _ (fun i _ => psum_congr 136 _ _ (fun j _ => by grind))
  have e3 := psum_add' 136 (fun j => c1*(b2 j*R j)) (fun j => c2*(b1 j*R j)) (fun j => (c1*b2 j+c2*b1 j)*R j)
    (fun k => by grind)
  rw [psum_mul 136 c1,psum_mul 136 c2] at e3
  rw [e2,←e1,e3]
  grind

/-! ## 3. A quadratic function with no linear and no cross term is diagonal -/

/-- The relief vector `e_i + e_j`. -/
def reliefPair (i j : Nat) : Nat → Rat := fun k => if k=i ∨ k=j then 1 else 0

theorem quad_at_zero (c : Rat) (b : Nat → Rat) (m : Nat → Nat → Rat) :
    c+psum 136 (fun j => b j*reliefZero j)+psum 136 (fun i => psum 136 (fun j => m i j*reliefZero i*reliefZero j))=c := by
  rw [psum_zero' 136 (fun j => b j*reliefZero j) (fun k _ => by unfold reliefZero; grind),
    psum_zero' 136 (fun i => psum 136 (fun j => m i j*reliefZero i*reliefZero j))
      (fun i _ => psum_zero' 136 _ (fun k _ => by unfold reliefZero; grind))]
  grind

theorem quad_at_unit (c : Rat) (b : Nat → Rat) (m : Nat → Nat → Rat) (j : Nat) (hj : j<136) (s : Rat) :
    c+psum 136 (fun k => b k*reliefUnit j s k)+psum 136 (fun i => psum 136 (fun k => m i k*reliefUnit j s i*reliefUnit j s k))
      =c+b j*s+m j j*s*s := by
  have hu : ∀ k, k≠j → reliefUnit j s k=0 := fun k hk => by unfold reliefUnit; simp [hk]
  have hj' : reliefUnit j s j=s := by unfold reliefUnit; simp
  rw [psum_eq_single 136 j _ hj (fun k _ hk => by rw [hu k hk]; grind),
    psum_eq_single 136 j _ hj (fun k _ hk => psum_zero' 136 _ (fun l _ => by rw [hu k hk]; grind)),
    psum_eq_single 136 j _ hj (fun k _ hk => by rw [hu k hk]; grind),hj']

theorem quad_at_pair (c : Rat) (b : Nat → Rat) (m : Nat → Nat → Rat) (i j : Nat) (hi : i<136) (hj : j<136) (hij : i≠j) :
    c+psum 136 (fun k => b k*reliefPair i j k)+psum 136 (fun k => psum 136 (fun l => m k l*reliefPair i j k*reliefPair i j l))
      =c+(b i+b j)+((m i i+m i j)+(m j i+m j j)) := by
  have hu : ∀ k, k≠i → k≠j → reliefPair i j k=0 := fun k h1 h2 => by unfold reliefPair; simp [h1,h2]
  have hi' : reliefPair i j i=1 := by unfold reliefPair; simp
  have hj' : reliefPair i j j=1 := by unfold reliefPair; simp
  rw [psum_eq_pair 136 i j _ hi hj hij (fun k _ h1 h2 => by rw [hu k h1 h2]; grind),
    psum_eq_pair 136 i j _ hi hj hij (fun k _ h1 h2 => psum_zero' 136 _ (fun l _ => by rw [hu k h1 h2]; grind)),
    psum_eq_pair 136 i j _ hi hj hij (fun k _ h1 h2 => by rw [hu k h1 h2]; grind),
    psum_eq_pair 136 i j _ hi hj hij (fun k _ h1 h2 => by rw [hu k h1 h2]; grind),hi',hj']
  grind

/-- **A degree-2 function of the reliefs with no linear term (`V(e_j) = V(-e_j)`) and no cross
term (`V(e_i+e_j) + V(0) = V(e_i) + V(e_j)`) is a diagonal quadratic.** -/
theorem diag_of_quadR (V : (Nat → Rat) → Rat) (hV : QuadR V)
    (hlin : ∀ j, j<136 → V (reliefUnit j 1)=V (reliefUnit j (-1)))
    (hcross : ∀ i j, i<136 → j<136 → i≠j → V (reliefPair i j)+V reliefZero=V (reliefUnit i 1)+V (reliefUnit j 1)) :
    ∃ c : Rat, ∃ a : Nat → Rat, ∀ R, V R=c+psum 136 (fun j => a j*R j*R j) := by
  obtain ⟨c,b,m,h⟩ := hV
  have hb : ∀ j, j<136 → b j=0 := by
    intro j hj
    have := hlin j hj
    rw [h,h,quad_at_unit c b m j hj,quad_at_unit c b m j hj] at this
    grind
  have hm : ∀ i j, i<136 → j<136 → i≠j → m i j+m j i=0 := by
    intro i j hi hj hij
    have := hcross i j hi hj hij
    rw [h,h,h,h,quad_at_pair c b m i j hi hj hij,quad_at_zero,quad_at_unit c b m i hi,quad_at_unit c b m j hj] at this
    grind
  refine ⟨c,fun j => m j j,fun R => ?_⟩
  rw [h R,psum_zero' 136 (fun j => b j*R j) (fun k hk => by rw [hb k hk]; grind)]
  have hS : psum 136 (fun i => psum 136 (fun j => m i j*R i*R j))=
      psum 136 (fun i => psum 136 (fun j => m j i*R i*R j)) := by
    rw [psum_comm 136 136 (fun i j => m i j*R i*R j)]
    exact psum_congr 136 _ _ (fun i _ => psum_congr 136 _ _ (fun j _ => by grind))
  have h2 : psum 136 (fun i => psum 136 (fun j => m i j*R i*R j))+
      psum 136 (fun i => psum 136 (fun j => m j i*R i*R j))=2*psum 136 (fun j => m j j*R j*R j) := by
    rw [←psum_add,←psum_mul]
    apply psum_congr
    intro i hi
    rw [←psum_add,psum_eq_single 136 i _ hi (fun k hk hki => by
      have := hm i k hi hk (fun e => hki e.symm)
      grind)]
    grind
  grind

/-! ## 4. Planar vectors of quadratic functions -/

def LinR2 (F : (Nat → Rat) → Q2) : Prop := LinR (fun R => (F R).1) ∧ LinR (fun R => (F R).2)
def QuadR2 (F : (Nat → Rat) → Q2) : Prop := QuadR (fun R => (F R).1) ∧ QuadR (fun R => (F R).2)
def QuadF (F : (Nat → Rat) → Rat × Q2) : Prop := QuadR (fun R => (F R).1) ∧ QuadR2 (fun R => (F R).2)

theorem quadR_const (c : Rat) : QuadR (fun _ => c) := quadR_of_linR (linR_const c)

theorem quadR_div {F : (Nat → Rat) → Rat} (hF : QuadR F) (k : Rat) : QuadR (fun R => F R/k) :=
  quadR_congr (quadR_smul k⁻¹ hF) (fun R => by rw [Rat.div_def,Rat.mul_comm])

theorem linR_mulc {F : (Nat → Rat) → Rat} (hF : LinR F) (k : Rat) : LinR (fun R => F R*k) :=
  linR_congr (linR_smul k hF) (fun _ => Rat.mul_comm _ _)

theorem linR_div {F : (Nat → Rat) → Rat} (hF : LinR F) (k : Rat) : LinR (fun R => F R/k) :=
  linR_congr (linR_smul k⁻¹ hF) (fun R => by rw [Rat.div_def,Rat.mul_comm])

theorem quadR_mulc {F : (Nat → Rat) → Rat} (hF : QuadR F) (k : Rat) : QuadR (fun R => F R*k) :=
  quadR_congr (quadR_smul k hF) (fun _ => Rat.mul_comm _ _)

theorem quadR2_const (v : Q2) : QuadR2 (fun _ => v) := ⟨quadR_const _,quadR_const _⟩

theorem quadR2_add {F G : (Nat → Rat) → Q2} (hF : QuadR2 F) (hG : QuadR2 G) : QuadR2 (fun R => add2 (F R) (G R)) :=
  ⟨quadR_add hF.1 hG.1,quadR_add hF.2 hG.2⟩

theorem quadR2_sub {F G : (Nat → Rat) → Q2} (hF : QuadR2 F) (hG : QuadR2 G) : QuadR2 (fun R => sub2 (F R) (G R)) :=
  ⟨quadR_sub hF.1 hG.1,quadR_sub hF.2 hG.2⟩

/-- A quadratic scalar times a constant vector. -/
theorem quadR2_scale_const {c : (Nat → Rat) → Rat} (hc : QuadR c) (v : Q2) : QuadR2 (fun R => scale2 (c R) v) :=
  ⟨quadR_mulc hc _,quadR_mulc hc _⟩

/-- Dot product of a quadratic vector with a constant vector. -/
theorem quadR_dot_const {F : (Nat → Rat) → Q2} (hF : QuadR2 F) (v : Q2) : QuadR (fun R => dot2 (F R) v) :=
  quadR_add (quadR_mulc hF.1 _) (quadR_mulc hF.2 _)

theorem quadR_det_const (v : Q2) {F : (Nat → Rat) → Q2} (hF : QuadR2 F) : QuadR (fun R => det2 v (F R)) :=
  quadR_sub (quadR_congr (quadR_smul v.1 hF.2) (fun _ => rfl)) (quadR_congr (quadR_smul v.2 hF.1) (fun _ => rfl))

/-! ## 5. The nominal field is quadratic in the reliefs -/

section Field
variable (P : Nat → Q2) (N : Nat) (L : LayoutState) (H : (Nat → Rat) → (Nat → Rat))
variable (hH : ∀ v, LinR (fun R => H R v))

include hH in
theorem gradient_lin (f : Tri) : LinR2 (fun R => gradient P (H R) f) := by
  have hx := linR_sub (hH f.2.1) (hH f.1)
  have hy := linR_sub (hH f.2.2) (hH f.1)
  unfold gradient
  exact ⟨linR_div (linR_sub (linR_mulc hx _) (linR_mulc hy _)) _,
    linR_div (linR_sub (linR_smul _ hy) (linR_smul _ hx)) _⟩

include hH in
theorem capG_lin (q : Nat) : LinR2 (fun R => capG P (H R) N L q) :=
  gradient_lin (lP P N L) (fun R => lH (H R) N L) (fun v => hH (lorig N L v)) (lface L q)

include hH in
theorem capS_quad (q : Nat) (p : Q2) : QuadR2 (fun R => capS P (H R) N L q p) := by
  have hG := capG_lin P N L H hH q
  have hd : LinR (fun R => dot2 (capG P (H R) N L q) p/2) :=
    linR_div (linR_add (linR_mulc hG.1 _) (linR_mulc hG.2 _)) _
  exact ⟨quadR_mul hd hG.1,quadR_mul hd hG.2⟩

include hH in
theorem fieldAt_quad (q : Nat) (fld : (Nat → Rat) → Rat × Q2) (hf : QuadF fld) (p : Q2) :
    QuadR2 (fun R => fieldAt P (H R) N L q (fld R) p) :=
  quadR2_add (capS_quad P N L H hH q p) (quadR2_add hf.2 (quadR2_scale_const hf.1 _))

/-- The field set by one `stepWith` (literally its `some` value). -/
def newField (uf : Q2 → Q2) (cs : Nat → Q2 → Q2) (lp : Nat → Q2) (gab : Nat × Nat × Nat) : Rat × Q2 :=
  (dot2 (sub2 (sub2 (uf (lp gab.2.2)) (uf (lp gab.2.1))) (cs gab.1 (sub2 (lp gab.2.2) (lp gab.2.1))))
      (J2 (sub2 (lp gab.2.2) (lp gab.2.1)))/dot2 (sub2 (lp gab.2.2) (lp gab.2.1)) (sub2 (lp gab.2.2) (lp gab.2.1)),
    sub2 (sub2 (uf (lp gab.2.1)) (cs gab.1 (lp gab.2.1)))
      (scale2 (dot2 (sub2 (sub2 (uf (lp gab.2.2)) (uf (lp gab.2.1))) (cs gab.1 (sub2 (lp gab.2.2) (lp gab.2.1))))
        (J2 (sub2 (lp gab.2.2) (lp gab.2.1)))/dot2 (sub2 (lp gab.2.2) (lp gab.2.1)) (sub2 (lp gab.2.2) (lp gab.2.1)))
        (J2 (lp gab.2.1))))

theorem stepWith_cases (uf : Q2 → Q2) (cs : Nat → Q2 → Q2) (lp : Nat → Q2)
    (acc : List (Option (Rat × Q2)) × List Nat) (gab : Nat × Nat × Nat) :
    stepWith uf cs lp acc gab=if (acc.1.getD gab.1 none).isSome then acc else
      (acc.1.set gab.1 (some (newField uf cs lp gab)), gab.1::acc.2) := stepWith_def' uf cs lp acc gab

theorem newField_quad (uf : (Nat → Rat) → Q2 → Q2) (cs : (Nat → Rat) → Nat → Q2 → Q2) (lp : Nat → Q2)
    (gab : Nat × Nat × Nat) (hu : ∀ p, QuadR2 (fun R => uf R p)) (hc : ∀ q p, QuadR2 (fun R => cs R q p)) :
    QuadF (fun R => newField (uf R) (cs R) lp gab) := by
  have hw := quadR2_sub (quadR2_sub (hu (lp gab.2.2)) (hu (lp gab.2.1))) (hc gab.1 (sub2 (lp gab.2.2) (lp gab.2.1)))
  have ho := quadR_div (quadR_dot_const hw (J2 (sub2 (lp gab.2.2) (lp gab.2.1))))
    (dot2 (sub2 (lp gab.2.2) (lp gab.2.1)) (sub2 (lp gab.2.2) (lp gab.2.1)))
  exact ⟨ho,quadR2_sub (quadR2_sub (hu _) (hc _ _)) (quadR2_scale_const ho _)⟩

end Field

/-! ## 6. Families of propagation states with uniform control flow -/

abbrev PSt := List (Option (Rat × Q2)) × List Nat

/-- Uniform control flow (stack, length, set pattern) and quadratic fields. -/
def Uni (fam : (Nat → Rat) → PSt) : Prop :=
  (∀ R, (fam R).2=(fam reliefZero).2) ∧ (∀ R, (fam R).1.length=(fam reliefZero).1.length) ∧
  (∀ R g, ((fam R).1.getD g none).isSome=((fam reliefZero).1.getD g none).isSome) ∧
  (∀ g, QuadF (fun R => ((fam R).1.getD g none).getD (0,(0,0))))

theorem uni_const (st : PSt) : Uni (fun _ => st) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => ⟨quadR_const _,quadR2_const _⟩⟩

theorem uni_step (uf : (Nat → Rat) → Q2 → Q2) (cs : (Nat → Rat) → Nat → Q2 → Q2) (lp : Nat → Q2)
    (hu : ∀ p, QuadR2 (fun R => uf R p)) (hc : ∀ q p, QuadR2 (fun R => cs R q p))
    (acc : (Nat → Rat) → PSt) (hA : Uni acc) (gab : Nat × Nat × Nat) :
    Uni (fun R => stepWith (uf R) (cs R) lp (acc R) gab) := by
  obtain ⟨h1,h2,h3,h4⟩ := hA
  simp only [stepWith_cases]
  by_cases hc0 : ((acc reliefZero).1.getD gab.1 none).isSome
  · have e : ∀ R, ((acc R).1.getD gab.1 none).isSome=true := fun R => by rw [h3]; exact hc0
    simp only [e,↓reduceIte]
    exact ⟨h1,h2,h3,h4⟩
  · have e : ∀ R, ((acc R).1.getD gab.1 none).isSome=false := fun R => by rw [h3]; simpa using hc0
    simp only [e,Bool.false_eq_true,↓reduceIte]
    refine ⟨fun R => by simp only []; rw [h1],fun R => by simp only [List.length_set]; exact h2 R,?_,?_⟩
    · intro R g
      simp only [getD_set_opt,h2 R]
      split <;> simp_all
    · intro g
      have hq := newField_quad uf cs lp gab hu hc
      by_cases hg : gab.1=g ∧ g<(acc reliefZero).1.length
      · have e2 : ∀ R, ((acc R).1.set gab.1 (some (newField (uf R) (cs R) lp gab))).getD g none=
            some (newField (uf R) (cs R) lp gab) := fun R => by
          rw [getD_set_opt,h2 R,ite_pos' _ _ hg]
        simp only [e2,Option.getD_some]; exact hq
      · have e2 : ∀ R, ((acc R).1.set gab.1 (some (newField (uf R) (cs R) lp gab))).getD g none=
            (acc R).1.getD g none := fun R => by
          rw [getD_set_opt,h2 R,ite_neg' _ _ hg]
        simp only [e2]; exact h4 g

theorem uni_fold (uf : (Nat → Rat) → Q2 → Q2) (cs : (Nat → Rat) → Nat → Q2 → Q2) (lp : Nat → Q2)
    (hu : ∀ p, QuadR2 (fun R => uf R p)) (hc : ∀ q p, QuadR2 (fun R => cs R q p)) :
    ∀ (l : List (Nat × Nat × Nat)) (acc : (Nat → Rat) → PSt), Uni acc →
      Uni (fun R => l.foldl (stepWith (uf R) (cs R) lp) (acc R))
  | [], _, hA => hA
  | gab::l, acc, hA => by
    simp only [List.foldl_cons]
    exact uni_fold uf cs lp hu hc l _ (uni_step uf cs lp hu hc acc hA gab)

section PropFam
variable (P : Nat → Q2) (N : Nat) (L : LayoutState) (H : (Nat → Rat) → (Nat → Rat))
variable (hH : ∀ v, LinR (fun R => H R v)) (sel : List (Nat × Nat × (Nat × Nat)))

include hH in
theorem uni_propStep (st : (Nat → Rat) → PSt) (hS : Uni st) :
    Uni (fun R => propStep P (H R) N L sel (st R)) := by
  obtain ⟨h1,h2,h3,h4⟩ := hS
  cases hs : (st reliefZero).2 with
  | nil =>
    have e : ∀ R, propStep P (H R) N L sel (st R)=st R := fun R =>
      propStep_nil P (H R) N L sel (st R) (by rw [h1,hs])
    simp only [e]; exact ⟨h1,h2,h3,h4⟩
  | cons f rest =>
    have e : ∀ R, propStep P (H R) N L sel (st R)=(adjOf sel f).foldl
        (stepWith (fieldAt P (H R) N L f (((st R).1.getD f none).getD (0,(0,0)))) (capS P (H R) N L) (lP P N L))
        ((st R).1,rest) := fun R => propStep_cons P (H R) N L sel (st R) f rest (by rw [h1,hs])
    simp only [e]
    refine uni_fold (fun R => fieldAt P (H R) N L f (((st R).1.getD f none).getD (0,(0,0))))
      (fun R => capS P (H R) N L) (lP P N L)
      (fun p => fieldAt_quad P N L H hH f _ (h4 f) p) (fun q p => capS_quad P N L H hH q p) (adjOf sel f)
      (fun R => ((st R).1,rest)) ⟨fun R => rfl,h2,h3,h4⟩

include hH in
theorem uni_iterN : ∀ (k : Nat) (st : (Nat → Rat) → PSt), Uni st →
    Uni (fun R => iterN (propStep P (H R) N L sel) k (st R))
  | 0, _, hS => hS
  | k+1, st, hS => uni_iterN k _ (uni_propStep P N L H hH sel st hS)

include hH in
/-- **The propagated fields have a relief-independent set pattern and are quadratic in the
reliefs.** -/
theorem propagate_uni (root : Nat) :
    (∀ R g, ((propagate P (H R) N L sel root).getD g none).isSome=
      ((propagate P (H reliefZero) N L sel root).getD g none).isSome) ∧
    ∀ g, QuadF (fun R => ((propagate P (H R) N L sel root).getD g none).getD (0,(0,0))) := by
  have := uni_iterN P N L H hH sel 1798 _ (uni_const (((List.replicate 1797 none).set root (some (0, (0,0)))), [root]))
  exact ⟨this.2.2.1,this.2.2.2⟩

end PropFam

/-! ## 7. Nominal values and row values are quadratic in the reliefs -/

theorem getD_map_list {α : Type} (l : List Nat) (F : Nat → List α) (i : Nat) :
    (l.map F).getD i []=(l[i]?.map F).getD [] := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]

theorem quadF_const (v : Rat × Q2) : QuadF (fun _ => v) := ⟨quadR_const _,quadR2_const _⟩

theorem nvWith_quad (lp : Nat → Q2) (prop : (Nat → Rat) → Nat → List (Option (Rat × Q2))) (ph : List (Rat × Q2))
    (cs : (Nat → Rat) → Nat → Q2 → Q2) (fa : (Nat → Rat) → Nat → Rat × Q2 → Q2 → Q2) (L : LayoutState) (q k : Nat)
    (hpat : ∀ R r g, ((prop R r).getD g none).isSome=((prop reliefZero r).getD g none).isSome)
    (hprop : ∀ r g, QuadF (fun R => ((prop R r).getD g none).getD (0,(0,0))))
    (hcs : ∀ q p, QuadR2 (fun R => cs R q p))
    (hfa : ∀ q (fld : (Nat → Rat) → Rat × Q2) p, QuadF fld → QuadR2 (fun R => fa R q (fld R) p)) :
    QuadR2 (fun R => nvWith lp (prop R) ph (cs R) (fa R) L q k) := by
  unfold nvWith
  dsimp only
  apply hfa
  have hp : ∀ R, (fun i => ((([0,1,2].map (fun i => prop R (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0))).getD i []).getD q none).isSome)=
      (fun i => ((([0,1,2].map (fun i => prop reliefZero (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0))).getD i []).getD q none).isSome) := by
    intro R; funext i
    rw [getD_map_list,getD_map_list]
    cases ([0,1,2] : List Nat)[i]? with
    | none => rfl
    | some r => exact hpat R _ q
  simp only [hp]
  generalize ([0,1,2] : List Nat).find? _=o
  cases o with
  | none => exact quadF_const _
  | some i =>
    simp only [Option.map_some,Option.getD_some]
    have hfl : QuadF (fun R => ((([0,1,2].map (fun i => prop R (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0))).getD i []).getD q none).getD (0,(0,0))) := by
      simp only [getD_map_list]
      cases ([0,1,2] : List Nat)[i]? with
      | none => exact quadF_const _
      | some r => exact hprop _ q
    exact ⟨quadR_add hfl.1 (quadR_const _),quadR2_add hfl.2 (quadR2_sub (quadR2_const _) (hcs _ _))⟩

/-- **The nominal value of every face corner is quadratic in the reliefs** (any points, base
heights, state). -/
theorem nominalValue_quad (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool) (q k : Nat) :
    QuadR2 (fun R => nominalValue P (heightsAt Hh R) nu O N e q k) := by
  have hH : ∀ v, LinR (fun R => heightsAt Hh R v) := fun v =>
    ⟨heightsAt Hh reliefZero v,fun j => reliefResponse j v,fun R => by
      show heightsAt Hh R v=heightsAt Hh reliefZero v+psum 136 (fun j => reliefResponse j v*R j)
      rw [heightsAt_expand Hh R v]; exact congrArg _ (psum_congr 136 _ _ (fun j _ => Rat.mul_comm _ _))⟩
  simp only [nominalValue_eq]
  exact nvWith_quad _ (fun R => propagate P (heightsAt Hh R) N (layoutOf P N e) (selectedHinges N e (layoutOf P N e))) _
    (fun R => capS P (heightsAt Hh R) N (layoutOf P N e)) (fun R => fieldAt P (heightsAt Hh R) N (layoutOf P N e)) _ q k
    (fun R r g => (propagate_uni P N _ (fun R => heightsAt Hh R) hH _ r).1 R g)
    (fun r g => (propagate_uni P N _ (fun R => heightsAt Hh R) hH _ r).2 g)
    (fun q p => capS_quad P N _ (fun R => heightsAt Hh R) hH q p)
    (fun q fld p hf => fieldAt_quad P N _ (fun R => heightsAt Hh R) hH q fld hf p)

/-- **Every contact row value is a polynomial of degree `≤ 2` in the 136 reliefs** (any points,
base heights, state, row). -/
theorem rowValue_quad (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool)
    (f g : Nat) (r : Row) : QuadR (fun R => rowValue P (heightsAt Hh R) nu O N e f g r) :=
  quadR_det_const r.2.2 (quadR2_sub (nominalValue_quad P Hh nu O N e g r.2.1) (nominalValue_quad P Hh nu O N e f r.1))

/-! ## 8. Lemma 6.5 ⟺ no linear and no cross terms -/

/-- **The residual of Lemma 6.5**: for every eligible decoded state and every emitted row of the
preliminary reference, the row value has no linear term and no cross term in the reliefs. -/
def NoCrossTerms (x : W) : Prop :=
  ∀ o, Con.preliminary x=some o → ∀ e : List Bool, e.length=2697 → decode (srcN x) e=true →
    Eligible (refP o) (srcN x) e → ∀ f g r, IsRow (refP o) (srcN x) e f g r →
      (∀ j, j<136 → rowValue (refP o) (heightsAt (refH o) (reliefUnit j 1)) nuC circumC (srcN x) e f g r=
          rowValue (refP o) (heightsAt (refH o) (reliefUnit j (-1))) nuC circumC (srcN x) e f g r) ∧
      (∀ i j, i<136 → j<136 → i≠j →
        rowValue (refP o) (heightsAt (refH o) (reliefPair i j)) nuC circumC (srcN x) e f g r+
          rowValue (refP o) (heightsAt (refH o) reliefZero) nuC circumC (srcN x) e f g r=
        rowValue (refP o) (heightsAt (refH o) (reliefUnit i 1)) nuC circumC (srcN x) e f g r+
          rowValue (refP o) (heightsAt (refH o) (reliefUnit j 1)) nuC circumC (srcN x) e f g r)

theorem diagonalQuadratic_of_noCross (x : W) (h : NoCrossTerms x) : DiagonalQuadratic x := by
  intro o ho e he hd hel f g r hr
  obtain ⟨h1,h2⟩ := h o ho e he hd hel f g r hr
  exact diag_of_quadR _ (rowValue_quad (refP o) (refH o) nuC circumC (srcN x) e f g r) h1 h2

theorem diag_at_unit (c : Rat) (a : Nat → Rat) (j : Nat) (hj : j<136) (s : Rat) :
    c+psum 136 (fun k => a k*reliefUnit j s k*reliefUnit j s k)=c+a j*s*s := by
  have hu : ∀ k, k≠j → reliefUnit j s k=0 := fun k hk => by unfold reliefUnit; simp [hk]
  have hj' : reliefUnit j s j=s := by unfold reliefUnit; simp
  rw [psum_eq_single 136 j _ hj (fun k _ hk => by rw [hu k hk]; grind),hj']

theorem diag_at_pair (c : Rat) (a : Nat → Rat) (i j : Nat) (hi : i<136) (hj : j<136) (hij : i≠j) :
    c+psum 136 (fun k => a k*reliefPair i j k*reliefPair i j k)=c+(a i+a j) := by
  have hu : ∀ k, k≠i → k≠j → reliefPair i j k=0 := fun k h1 h2 => by unfold reliefPair; simp [h1,h2]
  have hi' : reliefPair i j i=1 := by unfold reliefPair; simp
  have hj' : reliefPair i j j=1 := by unfold reliefPair; simp
  rw [psum_eq_pair 136 i j _ hi hj hij (fun k _ h1 h2 => by rw [hu k h1 h2]; grind),hi',hj']
  grind

theorem noCross_of_diagonalQuadratic (x : W) (h : DiagonalQuadratic x) : NoCrossTerms x := by
  intro o ho e he hd hel f g r hr
  obtain ⟨c,a,hca⟩ := h o ho e he hd hel f g r hr
  refine ⟨fun j hj => ?_,fun i j hi hj hij => ?_⟩
  · rw [hca,hca,diag_at_unit c a j hj,diag_at_unit c a j hj]; grind
  · rw [hca,hca,hca,hca,diag_at_pair c a i j hi hj hij,diag_at_unit c a i hi,diag_at_unit c a j hj,
      psum_zero' 136 (fun k => a k*reliefZero k*reliefZero k) (fun k _ => by unfold reliefZero; grind)]
    grind

/-- **Lemma 6.5 is exactly the absence of linear and cross terms.** -/
theorem diagonalForm_iff_noCross (x : W) : DiagonalForm x ↔ NoCrossTerms x := by
  rw [diagonalForm_iff_quadratic]
  exact ⟨noCross_of_diagonalQuadratic x,diagonalQuadratic_of_noCross x⟩

/-- **Lemma 6.8 (X1 row gap)** with Lemma 6.5 replaced by `NoCrossTerms` and Lemma 6.7
discharged (`ConvexUnfolding.Nets.Heights.Bridges`). -/
theorem x1_row_gap_nc (hS : ∀ x src, BinarySource.parse x=some src → StateRowBound x)
    (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (hN : NoCrossTerms x) (hZ : NoZeroRow x)
    (o o' : SectionD.BinarySourceAssembly.Output) (ho : Con.preliminary x=some o)
    (ho' : Con.reference coeffHeight x=some o')
    (e : List Bool) (he : e.length=2697) (hd : decode (srcN x) e=true) (hel : Eligible (refP o) (srcN x) e)
    (f g : Nat) (r : Row) (hr : IsRow (refP o) (srcN x) e f g r) :
    radius (rowGapExponent (coeffHeight x))≤rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r ∨
      rowValue (refP o') (refH o') nuC circumC (srcN x) e f g r≤-radius (rowGapExponent (coeffHeight x)) :=
  x1_row_gap_ref hS x src hx ((diagonalForm_iff_noCross x).mpr hN) hZ o o' ho ho' e he hd hel f g r hr

end ConvexUnfolding.SectionI.Ext
