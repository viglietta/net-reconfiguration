module

public import ConvexUnfolding.Nets.Body.Defs
public import ConvexUnfolding.Polyhedron.CircuitProgram

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A sound abstract (bounding) annotator for shared straight-line circuits

Module `ConvexUnfolding.Nets.Body.AbsAnnotate`, namespace `ConvexUnfolding.SectionI.Con`.

Purpose: bound `AnalyticCircuit.annotate` (hence `checkBody`'s `domain`/`error`) for circuits whose
constant leaves are only known to lie in given balls (the input-dependent reliefs), by one memoised
pass over a shared straight-line program, instead of by recursion over unshared `Expr` trees.

* `Ball` (`c ± r`), `Ball.Mem`; sound ball arithmetic `ball_add`, `ball_neg`, `ball_mul`, `ball_inv`,
  `ball_widen` (outward rounding).
* `MLe` (an `Option Nat` majorant exponent bounded by an abstract one; abstract `none` means
  "certainly zero") and monotonicity of `esum`, `eprod`, `esum3`, `Majorants.add/mul/inv`.
* `recip_le`: `1 ≤ X·|v| → reciprocalExponent v ≤ bitLength X + 2`; `recipBound`.
* `AbsAnn` (ball for the jet value, abstract majorants, domain), `Covers A a`, abstract operations and
  `covers_neg/add/mul/inv`, `covers_round`.
* `SInstr` (an `Instruction` or a symbolic constant `sym k`), `SInstr.inst vals`, the memoised
  abstract runner `absRun`, and **`absRun_sound`**: if `absRun` succeeds and every symbol's abstract
  annotation covers `Annotation.constant (vals k)`, then the concrete `CircuitProgram.run` of the
  instantiated program succeeds and every concrete node annotation (`= annotate` of its expression,
  inherited `run_correct`) is covered.

Not done here: expressing the 887 fixed births as such a program, and any bound on the actual
construction. The global classification is open.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.AnalyticCircuit ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionB.RationalCircuitIdentities (Jet)
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)

/-! ## Absolute value and balls -/

/-- Absolute value of a rational. -/
def rabs (q : Rat) : Rat := if 0≤q then q else -q

theorem rabs_nonneg (q : Rat) : 0≤rabs q := by
  unfold rabs; split <;> grind

theorem bounded_rabs (x : Rat) : Bounded x (rabs x) := by
  unfold rabs Bounded; split <;> grind

theorem bounded_smul (k x M : Rat) (h : Bounded x M) : Bounded (k*x) (rabs k*M) := by
  unfold rabs
  split
  · exact bounded_scale k x M (by assumption) h
  · have h2 := bounded_scale (-k) x M (by grind) h
    have h3 := bounded_neg _ _ h2
    have e : -(-k*x)=k*x := by grind
    rw [e] at h3; exact h3

/-- The ball `c ± r`. -/
structure Ball where
  c : Rat
  r : Rat
  deriving Repr, DecidableEq

def Ball.Mem (B : Ball) (q : Rat) : Prop := Bounded (q-B.c) B.r

def Ball.add (A B : Ball) : Ball := ⟨A.c+B.c,A.r+B.r⟩
def Ball.neg (A : Ball) : Ball := ⟨-A.c,A.r⟩
def Ball.mul (A B : Ball) : Ball := ⟨A.c*B.c,rabs A.c*B.r+rabs B.c*A.r+A.r*B.r⟩
/-- Lower bound of `|v|` on the ball. -/
def Ball.low (A : Ball) : Rat := rabs A.c-A.r
def Ball.inv (A : Ball) : Ball := ⟨1/A.c,(1/rabs A.c)*(A.r*(1/A.low))⟩

theorem ball_add (A B : Ball) (x y : Rat) (hx : A.Mem x) (hy : B.Mem y) : (A.add B).Mem (x+y) := by
  have h := bounded_add _ _ _ _ hx hy
  unfold Ball.Mem Ball.add; simp only
  have e : x+y-(A.c+B.c)=(x-A.c)+(y-B.c) := by grind
  rw [e]; exact h

theorem ball_neg (A : Ball) (x : Rat) (hx : A.Mem x) : A.neg.Mem (-x) := by
  have h := bounded_neg _ _ hx
  unfold Ball.Mem Ball.neg; simp only
  have e : -x- -A.c= -(x-A.c) := by grind
  rw [e]; exact h

theorem ball_mul (A B : Ball) (x y : Rat) (hx : A.Mem x) (hy : B.Mem y) : (A.mul B).Mem (x*y) := by
  have h1 := bounded_smul A.c (y-B.c) B.r hy
  have h2 := bounded_smul B.c (x-A.c) A.r hx
  have h3 := bounded_mul _ _ _ _ hx hy
  have h := bounded_add _ _ _ _ (bounded_add _ _ _ _ h1 h2) h3
  unfold Ball.Mem Ball.mul; simp only
  have e : x*y-A.c*B.c=A.c*(y-B.c)+B.c*(x-A.c)+(x-A.c)*(y-B.c) := by grind
  rw [e]; exact h

theorem low_le (A : Ball) (x : Rat) (hx : A.Mem x) (hl : 0<A.low) : A.low≤x ∨ x≤-A.low := by
  have h0 : 0<rabs A.c-A.r := hl
  unfold Ball.Mem Bounded at hx
  unfold Ball.low
  unfold rabs at h0 ⊢
  split at h0 <;> grind

theorem ball_inv (A : Ball) (x : Rat) (hx : A.Mem x) (hl : 0<A.low) : x≠0 ∧ A.inv.Mem (1/x) := by
  have hlx := low_le A x hx hl
  have hx0 : x≠0 := by rcases hlx with h|h <;> grind
  have hc0 : A.c≠0 := by
    intro hc; unfold Ball.low rabs at hl; rw [hc] at hl; unfold Ball.Mem Bounded at hx; grind
  refine ⟨hx0,?_⟩
  have hi := inverse_bound x A.low hl hlx
  have hd : Bounded (A.c-x) A.r := by
    have := bounded_neg _ _ hx
    have e : -(x-A.c)=A.c-x := by grind
    rw [e] at this; exact this
  have hm := bounded_mul _ _ _ _ hd hi
  have hs := bounded_smul (1/A.c) _ _ hm
  have hrc : rabs (1/A.c)=1/rabs A.c := by
    have hinv : A.c⁻¹*A.c=1 := Rat.inv_mul_cancel _ hc0
    have hd : (1:Rat)/A.c=A.c⁻¹ := by rw [Rat.div_def,Rat.one_mul]
    unfold rabs
    rw [hd]
    by_cases h : 0≤A.c
    · have hp : 0<A.c := by grind
      have h2 : 0<A.c⁻¹ := Rat.inv_pos.mpr hp
      have h3 : 0≤A.c⁻¹ := by grind
      simp only [h,h3,ite_true]
      exact hd.symm
    · have hlt : 0< -A.c := by grind
      have h2 : 0<(-A.c)⁻¹ := Rat.inv_pos.mpr hlt
      have h4 : (-A.c)⁻¹= -A.c⁻¹ := Rat.inv_eq_of_mul_eq_one (by grind)
      have h3 : ¬ 0≤A.c⁻¹ := by grind
      simp only [h,h3,ite_false]
      rw [←h4,Rat.div_def,Rat.one_mul]
  rw [hrc] at hs
  unfold Ball.Mem Ball.inv; simp only
  have e : 1/x-1/A.c=1/A.c*((A.c-x)*(1/x)) := by
    grind
  rw [e]; exact hs

theorem ball_widen (A : Ball) (c' r' : Rat) (x : Rat) (hx : A.Mem x) (h : rabs (A.c-c')+A.r≤r') :
    (Ball.mk c' r').Mem x := by
  have h1 := bounded_add _ _ _ _ hx (bounded_rabs (A.c-c'))
  have e : x-A.c+(A.c-c')=x-c' := by grind
  rw [e] at h1
  unfold Ball.Mem; simp only
  exact bounded_mono _ _ _ h1 (by grind)

/-! ## Abstract majorant exponents -/

/-- A concrete majorant exponent is bounded by an abstract one (`none` abstract: certainly `none`). -/
def MLe : Option Nat → Option Nat → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => a≤b

theorem mle_refl (a : Option Nat) : MLe a a := by
  cases a <;> simp [MLe]

theorem mle_esum {a b A B : Option Nat} (h1 : MLe a A) (h2 : MLe b B) : MLe (esum a b) (esum A B) := by
  cases a <;> cases b <;> cases A <;> cases B <;> simp_all [MLe,esum] <;> omega

theorem mle_eprod {a b A B : Option Nat} (h1 : MLe a A) (h2 : MLe b B) : MLe (eprod a b) (eprod A B) := by
  cases a <;> cases b <;> cases A <;> cases B <;> simp_all [MLe,eprod] <;> omega

theorem mle_esum3 {a b c A B C : Option Nat} (h1 : MLe a A) (h2 : MLe b B) (h3 : MLe c C) :
    MLe (esum3 a b c) (esum3 A B C) := by
  cases a <;> cases b <;> cases c <;> cases A <;> cases B <;> cases C <;>
    simp_all [MLe,esum3,esum] <;> omega

/-- Componentwise `MLe` of majorant records. -/
def MajLe (a A : Majorants) : Prop := MLe a.value A.value ∧ MLe a.first A.first ∧ MLe a.second A.second

theorem majLe_add {a b A B : Majorants} (h1 : MajLe a A) (h2 : MajLe b B) : MajLe (a.add b) (A.add B) :=
  ⟨mle_esum h1.1 h2.1,mle_esum h1.2.1 h2.2.1,mle_esum h1.2.2 h2.2.2⟩

theorem majLe_mul {a b A B : Majorants} (h1 : MajLe a A) (h2 : MajLe b B) : MajLe (a.mul b) (A.mul B) :=
  ⟨mle_eprod h1.1 h2.1,mle_esum (mle_eprod h1.2.1 h2.1) (mle_eprod h1.1 h2.2.1),
   mle_esum3 (mle_eprod h1.2.2 h2.1) (mle_eprod (mle_refl _) (mle_eprod h1.2.1 h2.2.1))
     (mle_eprod h1.1 h2.2.2)⟩

theorem mle_some (m M : Nat) (h : m≤M) : MLe (some m) (some M) := h

theorem majLe_inv {a A : Majorants} (m M : Nat) (h1 : MajLe a A) (hm : m≤M) :
    MajLe (a.inv m) (A.inv M) := by
  have h2 : MLe (some (2*m)) (some (2*M)) := mle_some _ _ (by omega)
  have h3 : MLe (some (3*m)) (some (3*M)) := mle_some _ _ (by omega)
  exact ⟨mle_some _ _ hm,mle_eprod h1.2.1 h2,
    mle_esum (mle_eprod (mle_refl _) (mle_eprod h1.2.1 (mle_eprod h1.2.1 h3))) (mle_eprod h1.2.2 h2)⟩

/-! ## Reciprocal exponents from a magnitude lower bound -/

theorem num_div_den' (v : Rat) : (v.num : Rat)/(v.den : Rat)=v := by
  have h := Rat.num_divInt_den v
  rw [Rat.divInt_eq_div] at h
  exact_mod_cast h

theorem num_pos' (l : Rat) (hl : 0<l) : 0<l.num := by
  have h1 : 0≤l.num := Rat.num_nonneg.mpr (Rat.le_of_lt hl)
  have h2 : l.num≠0 := fun h => by rw [Rat.num_eq_zero] at h; rw [h] at hl; exact absurd hl (by decide)
  omega

theorem rabs_eq_natAbs_div (v : Rat) : rabs v=(v.num.natAbs : Rat)/(v.den : Rat) := by
  have hv : (v.num : Rat)/(v.den : Rat)=v := num_div_den' v
  have hden : (0:Rat)<v.den := by exact_mod_cast v.den_pos
  unfold rabs
  by_cases h : 0≤v
  · have hn : 0≤v.num := Rat.num_nonneg.mpr h
    have hc : ((v.num.natAbs : Nat) : Rat)=(v.num : Rat) := by
      have : ((v.num.natAbs : Nat) : Int)=v.num := Int.natAbs_of_nonneg hn
      exact_mod_cast this
    simp only [h,ite_true]
    rw [hc]; exact hv.symm
  · have hn : v.num<0 := by
      have : ¬ 0≤v.num := fun h' => h (Rat.num_nonneg.mp h')
      omega
    have hc : ((v.num.natAbs : Nat) : Rat)= -(v.num : Rat) := by
      have : ((v.num.natAbs : Nat) : Int)= -v.num := by omega
      exact_mod_cast this
    simp only [h,ite_false]
    rw [hc]
    have : (v.den:Rat)≠0 := by grind
    grind

theorem recip_le (v : Rat) (X : Nat) (hv : v≠0) (h : 1≤(X : Rat)*rabs v) :
    reciprocalExponent v≤bitLength X+2 := by
  rw [rabs_eq_natAbs_div] at h
  have hden : (0:Rat)<v.den := by exact_mod_cast v.den_pos
  have hn0 : v.num.natAbs≠0 := by
    intro hz; apply hv; exact Rat.num_eq_zero.mp (Int.natAbs_eq_zero.mp hz)
  have hle : (v.den : Rat)≤(X : Rat)*(v.num.natAbs : Rat) := by
    have e : (X : Rat)*((v.num.natAbs : Rat)/(v.den : Rat))*(v.den : Rat)=(X : Rat)*(v.num.natAbs : Rat) := by
      have : (v.den : Rat)≠0 := by grind
      grind
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hden)
    rw [e,Rat.one_mul] at this; exact this
  have hleN : v.den≤X*v.num.natAbs := by exact_mod_cast hle
  have hdl := bitLength_lower v.den (Nat.pos_iff_ne_zero.mp v.den_pos)
  have hXu := bitLength_upper X
  have hnu := bitLength_upper v.num.natAbs
  have hprod : X*v.num.natAbs≤2^(bitLength X)*2^(bitLength v.num.natAbs) := Nat.mul_le_mul hXu hnu
  rw [←Nat.pow_add] at hprod
  have hpow : 2^(bitLength v.den-1)≤2^(bitLength X+bitLength v.num.natAbs) := by omega
  have hexp := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hpow
  unfold reciprocalExponent
  omega

/-- A natural `X` with `1 ≤ X·ℓ` for `ℓ > 0` (namely `⌊1/ℓ⌋ + 1`). -/
def recipNat (l : Rat) : Nat := l.den/l.num.natAbs+1

theorem recipNat_spec (l : Rat) (hl : 0<l) : 1≤(recipNat l : Rat)*l := by
  have hv : (l.num : Rat)/(l.den : Rat)=l := num_div_den' l
  have hn : 0<l.num := num_pos' l hl
  have hden : (0:Rat)<l.den := by exact_mod_cast l.den_pos
  have hc : ((l.num.natAbs : Nat) : Rat)=(l.num : Rat) := by
    have : ((l.num.natAbs : Nat) : Int)=l.num := Int.natAbs_of_nonneg (by omega)
    exact_mod_cast this
  have ha : 0<l.num.natAbs := by omega
  have hdm := Nat.lt_mul_div_succ l.den ha
  have hN : (l.den : Rat)<(l.num.natAbs : Rat)*((l.den/l.num.natAbs+1 : Nat) : Rat) := by exact_mod_cast hdm
  rw [hc] at hN
  show 1≤((l.den/l.num.natAbs+1 : Nat) : Rat)*l
  generalize ((l.den/l.num.natAbs+1 : Nat) : Rat)=X at hN ⊢
  rw [←hv]
  have : (l.den:Rat)≠0 := by grind
  have key : X*((l.num : Rat)/(l.den : Rat))=((l.num : Rat)*X)/(l.den : Rat) := by grind
  rw [key,Rat.div_def]
  have hi : 0≤(l.den:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hden)
  have hm := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hN) hi
  have e : (l.den:Rat)*(l.den:Rat)⁻¹=1 := by rw [Rat.mul_comm]; exact Rat.inv_mul_cancel _ this
  rw [e] at hm
  exact hm

/-- Upper bound of `reciprocalExponent` on a ball with positive `low`. -/
def recipBound (B : Ball) : Nat := bitLength (recipNat B.low)+2

theorem recipBound_spec (B : Ball) (v : Rat) (hv : B.Mem v) (hl : 0<B.low) :
    reciprocalExponent v≤recipBound B := by
  have hlx := low_le B v hv hl
  have hv0 : v≠0 := by rcases hlx with h|h <;> grind
  apply recip_le v _ hv0
  have hs := recipNat_spec B.low hl
  have hr : B.low≤rabs v := by unfold rabs; split <;> rcases hlx with h|h <;> grind
  have hX : (0:Rat)≤(recipNat B.low : Rat) := by exact_mod_cast Nat.zero_le _
  have := Rat.mul_le_mul_of_nonneg_left hr hX
  grind

/-! ## Abstract annotations -/

/-- Abstract annotation: a ball for the jet value, abstract majorants and a domain bound. -/
structure AbsAnn where
  val : Ball
  bounds : Majorants
  domain : Nat
  deriving Repr

/-- `A` bounds the concrete annotation `a`. -/
def Covers (A : AbsAnn) (a : Annotation) : Prop :=
  A.val.Mem a.jet.value ∧ MajLe a.bounds A.bounds ∧ a.domain≤A.domain

def AbsAnn.exact (a : Annotation) : AbsAnn := ⟨⟨a.jet.value,0⟩,a.bounds,a.domain⟩
def AbsAnn.neg (A : AbsAnn) : AbsAnn := ⟨A.val.neg,A.bounds,A.domain⟩
def AbsAnn.add (A B : AbsAnn) : AbsAnn := ⟨A.val.add B.val,A.bounds.add B.bounds,max A.domain B.domain⟩
def AbsAnn.mul (A B : AbsAnn) : AbsAnn := ⟨A.val.mul B.val,A.bounds.mul B.bounds,max A.domain B.domain⟩
def AbsAnn.signDomain (A : AbsAnn) : Nat :=
  match A.bounds.first with
  | none => A.domain
  | some d => max A.domain (recipBound A.val+d+2)
/-- Abstract inverse (meaningful when `0 < A.val.low`). -/
def AbsAnn.inv (A : AbsAnn) : AbsAnn := ⟨A.val.inv,A.bounds.inv (recipBound A.val+1),A.signDomain⟩

theorem majLe_refl (a : Majorants) : MajLe a a := ⟨mle_refl _,mle_refl _,mle_refl _⟩

theorem covers_exact (a : Annotation) : Covers (AbsAnn.exact a) a := by
  refine ⟨?_,majLe_refl _,Nat.le_refl _⟩
  unfold Ball.Mem AbsAnn.exact; simp only
  rw [Rat.sub_self]; exact bounded_zero 0 (Rat.le_refl)

theorem covers_neg (A : AbsAnn) (a : Annotation) (h : Covers A a) : Covers A.neg a.neg :=
  ⟨ball_neg _ _ h.1,h.2.1,h.2.2⟩

theorem covers_add (A B : AbsAnn) (a b : Annotation) (ha : Covers A a) (hb : Covers B b) :
    Covers (A.add B) (a.add b) :=
  ⟨ball_add _ _ _ _ ha.1 hb.1,majLe_add ha.2.1 hb.2.1,
   by simp only [Annotation.add,AbsAnn.add]; have := ha.2.2; have := hb.2.2; omega⟩

theorem covers_mul (A B : AbsAnn) (a b : Annotation) (ha : Covers A a) (hb : Covers B b) :
    Covers (A.mul B) (a.mul b) :=
  ⟨ball_mul _ _ _ _ ha.1 hb.1,majLe_mul ha.2.1 hb.2.1,
   by simp only [Annotation.mul,AbsAnn.mul]; have := ha.2.2; have := hb.2.2; omega⟩

theorem covers_inv (A : AbsAnn) (a : Annotation) (h : Covers A a) (hl : 0<A.val.low) :
    a.jet.value≠0 ∧ Covers A.inv a.inv := by
  obtain ⟨hv,hi⟩ := ball_inv A.val a.jet.value h.1 hl
  have hr := recipBound_spec A.val a.jet.value h.1 hl
  refine ⟨hv,?_,majLe_inv _ _ h.2.1 (by omega),?_⟩
  · exact hi
  · show signDomain a≤A.signDomain
    have hf := h.2.1.2.1
    have hd := h.2.2
    unfold signDomain AbsAnn.signDomain
    revert hf
    cases a.bounds.first <;> cases A.bounds.first <;> simp [MLe] <;> omega

theorem covers_widen (A : AbsAnn) (a : Annotation) (c' r' : Rat) (h : Covers A a)
    (hw : rabs (A.val.c-c')+A.val.r≤r') : Covers ⟨⟨c',r'⟩,A.bounds,A.domain⟩ a :=
  ⟨ball_widen A.val c' r' _ h.1 hw,h.2.1,h.2.2⟩

/-! ## The memoised abstract runner over shared straight-line programs -/

/-- A straight-line instruction, or a symbolic constant `sym k` (an input-dependent leaf). -/
inductive SInstr where
  | ins (i : Instruction)
  | sym (k : Nat)
  deriving Repr

/-- Instantiate the symbolic constants. -/
def SInstr.inst (vals : Nat → Rat) : SInstr → Instruction
  | .ins i => i
  | .sym k => .constant (vals k)

/-- One abstract step. -/
def absInstr (symA : Nat → AbsAnn) (env : List AbsAnn) : SInstr → Option AbsAnn
  | .sym k => some (symA k)
  | .ins (.constant q) => some (AbsAnn.exact (Annotation.constant q))
  | .ins .parameter => some (AbsAnn.exact Annotation.parameter)
  | .ins (.negate a) => do return (← env[a]?).neg
  | .ins (.add a b) => do return (← env[a]?).add (← env[b]?)
  | .ins (.multiply a b) => do return (← env[a]?).mul (← env[b]?)
  | .ins (.inverse a) => do
      let A ← env[a]?
      if 0<A.val.low then some A.inv else none

/-- The abstract run (memoised: one abstract annotation per register). -/
def absRun (symA : Nat → AbsAnn) : List AbsAnn → List SInstr → Option (List AbsAnn)
  | env,[] => some env
  | env,i::is => do absRun symA (env++[← absInstr symA env i]) is

/-- Register-wise covering of a concrete node environment. -/
def EnvCovers (aenv : List AbsAnn) (env : List Node) : Prop :=
  aenv.length=env.length ∧ ∀ (i : Nat) (A : AbsAnn) (n : Node), aenv[i]?=some A → env[i]?=some n →
    Covers A n.annotation

theorem envCovers_get {aenv : List AbsAnn} {env : List Node} (h : EnvCovers aenv env) {i : Nat}
    {A : AbsAnn} (hA : aenv[i]?=some A) : ∃ n, env[i]?=some n ∧ Covers A n.annotation := by
  have hi : i<aenv.length := by
    rcases Nat.lt_or_ge i aenv.length with hlt|hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hA; cases hA
  have hi' : i<env.length := by rw [←h.1]; exact hi
  exact ⟨env[i],List.getElem?_eq_getElem hi',h.2 i A _ hA (List.getElem?_eq_getElem hi')⟩

theorem envCovers_append {aenv : List AbsAnn} {env : List Node} (h : EnvCovers aenv env)
    (A : AbsAnn) (n : Node) (hc : Covers A n.annotation) : EnvCovers (aenv++[A]) (env++[n]) := by
  refine ⟨by simp [h.1],?_⟩
  intro i B m hB hm
  rcases Nat.lt_or_ge i aenv.length with hlt|hge
  · rw [List.getElem?_append_left hlt] at hB
    rw [List.getElem?_append_left (by rw [←h.1]; exact hlt)] at hm
    exact h.2 i B m hB hm
  · rw [List.getElem?_append_right hge] at hB
    rw [List.getElem?_append_right (by rw [←h.1]; exact hge)] at hm
    rw [h.1] at hB
    rcases Nat.lt_or_ge (i-env.length) 1 with h1|h1
    · have e : i-env.length=0 := by omega
      rw [e] at hB hm
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hB hm
      subst hB; subst hm; exact hc
    · rw [List.getElem?_eq_none (by simp; omega)] at hB; cases hB

theorem absInstr_sound (symA : Nat → AbsAnn) (vals : Nat → Rat)
    (hsym : ∀ k, Covers (symA k) (Annotation.constant (vals k)))
    (aenv : List AbsAnn) (env : List Node) (h : EnvCovers aenv env) (si : SInstr) (A : AbsAnn)
    (ha : absInstr symA aenv si=some A) :
    ∃ n, instruction env (si.inst vals)=some n ∧ Covers A n.annotation := by
  cases si with
  | sym k =>
    simp only [absInstr,Option.some.injEq] at ha; subst ha
    exact ⟨⟨.const (vals k),Annotation.constant (vals k)⟩,rfl,hsym k⟩
  | ins i =>
    cases i with
    | constant q =>
      simp only [absInstr,Option.some.injEq] at ha; subst ha
      exact ⟨⟨.const q,Annotation.constant q⟩,rfl,covers_exact _⟩
    | parameter =>
      simp only [absInstr,Option.some.injEq] at ha; subst ha
      exact ⟨⟨.param,Annotation.parameter⟩,rfl,covers_exact _⟩
    | negate a =>
      simp only [absInstr] at ha
      obtain ⟨B,hB,hA⟩ := Option.bind_eq_some_iff.mp ha
      cases Option.some.inj hA
      obtain ⟨n,hn,hc⟩ := envCovers_get h hB
      exact ⟨⟨.neg n.expression,n.annotation.neg⟩,by simp [SInstr.inst,instruction,hn],covers_neg _ _ hc⟩
    | add a b =>
      simp only [absInstr] at ha
      obtain ⟨B,hB,hA⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨C,hC,hA⟩ := Option.bind_eq_some_iff.mp hA
      cases Option.some.inj hA
      obtain ⟨n,hn,hc⟩ := envCovers_get h hB
      obtain ⟨m,hm,hd⟩ := envCovers_get h hC
      exact ⟨⟨.add n.expression m.expression,n.annotation.add m.annotation⟩,
        by simp [SInstr.inst,instruction,hn,hm],covers_add _ _ _ _ hc hd⟩
    | multiply a b =>
      simp only [absInstr] at ha
      obtain ⟨B,hB,hA⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨C,hC,hA⟩ := Option.bind_eq_some_iff.mp hA
      cases Option.some.inj hA
      obtain ⟨n,hn,hc⟩ := envCovers_get h hB
      obtain ⟨m,hm,hd⟩ := envCovers_get h hC
      exact ⟨⟨.mul n.expression m.expression,n.annotation.mul m.annotation⟩,
        by simp [SInstr.inst,instruction,hn,hm],covers_mul _ _ _ _ hc hd⟩
    | inverse a =>
      simp only [absInstr] at ha
      obtain ⟨B,hB,hA⟩ := Option.bind_eq_some_iff.mp ha
      by_cases hl : 0<B.val.low
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)] at hA
        cases Option.some.inj hA
        obtain ⟨n,hn,hc⟩ := envCovers_get h hB
        obtain ⟨hz,hi⟩ := covers_inv _ _ hc hl
        exact ⟨⟨.inv n.expression,n.annotation.inv⟩,by simp [SInstr.inst,instruction,hn,hz],hi⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hl)] at hA; cases hA

/-- **Soundness of the memoised abstract runner.** -/
theorem absRun_sound (symA : Nat → AbsAnn) (vals : Nat → Rat)
    (hsym : ∀ k, Covers (symA k) (Annotation.constant (vals k))) :
    ∀ (prog : List SInstr) (aenv : List AbsAnn) (env : List Node) (aout : List AbsAnn),
      EnvCovers aenv env → absRun symA aenv prog=some aout →
      ∃ out, run env (prog.map (SInstr.inst vals))=some out ∧ EnvCovers aout out
  | [], aenv, env, aout, h, ha => by
    simp only [absRun,Option.some.injEq] at ha; subst ha
    exact ⟨env,rfl,h⟩
  | si::prog, aenv, env, aout, h, ha => by
    simp only [absRun] at ha
    obtain ⟨A,hA,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨n,hn,hc⟩ := absInstr_sound symA vals hsym aenv env h si A hA
    obtain ⟨out,hout,hcov⟩ := absRun_sound symA vals hsym prog _ _ aout (envCovers_append h A n hc) ha
    exact ⟨out,by simp [run,hn,hout],hcov⟩

/-- Corollary for a closed program: every output register's actual `annotate` is covered. -/
theorem absRun_annotate (symA : Nat → AbsAnn) (vals : Nat → Rat)
    (hsym : ∀ k, Covers (symA k) (Annotation.constant (vals k))) (prog : List SInstr)
    (aout : List AbsAnn) (ha : absRun symA [] prog=some aout) :
    ∃ out, run [] (prog.map (SInstr.inst vals))=some out ∧ EnvCovers aout out ∧
      ∀ n, n∈out → annotate n.expression=some n.annotation := by
  obtain ⟨out,hr,hc⟩ := absRun_sound symA vals hsym prog [] [] aout ⟨rfl,by simp⟩ ha
  exact ⟨out,hr,hc,run_correct [] _ out (by simp) hr⟩

/-! ## Certificate-table form (kernel-friendly: local checks against a literal table) -/

/-- Abstract order: ball inclusion, majorants and domain. -/
def AbsLe (A B : AbsAnn) : Prop :=
  rabs (A.val.c-B.val.c)+A.val.r≤B.val.r ∧ MajLe A.bounds B.bounds ∧ A.domain≤B.domain

def mleB : Option Nat → Option Nat → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => decide (a≤b)

theorem mleB_iff (a b : Option Nat) : mleB a b=true ↔ MLe a b := by
  cases a <;> cases b <;> simp [mleB,MLe]

def absLeB (A B : AbsAnn) : Bool :=
  decide (rabs (A.val.c-B.val.c)+A.val.r≤B.val.r) && mleB A.bounds.value B.bounds.value &&
    mleB A.bounds.first B.bounds.first && mleB A.bounds.second B.bounds.second && decide (A.domain≤B.domain)

theorem absLeB_sound (A B : AbsAnn) (h : absLeB A B=true) : AbsLe A B := by
  simp only [absLeB,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := h
  exact ⟨h1,⟨(mleB_iff _ _).mp h2,(mleB_iff _ _).mp h3,(mleB_iff _ _).mp h4⟩,h5⟩

theorem mle_trans {a b c : Option Nat} (h1 : MLe a b) (h2 : MLe b c) : MLe a c := by
  cases a <;> cases b <;> cases c <;> simp_all [MLe] <;> omega

theorem covers_mono (A B : AbsAnn) (a : Annotation) (h : Covers A a) (hle : AbsLe A B) : Covers B a :=
  ⟨ball_widen A.val B.val.c B.val.r _ h.1 hle.1,
   ⟨mle_trans h.2.1.1 hle.2.1.1,mle_trans h.2.1.2.1 hle.2.1.2.1,mle_trans h.2.1.2.2 hle.2.1.2.2⟩,
   Nat.le_trans h.2.2 hle.2.2⟩

/-- One abstract step reading earlier registers (indices `< i`) from a lookup function. -/
def absAt (symA : Nat → AbsAnn) (look : Nat → AbsAnn) (i : Nat) : SInstr → Option AbsAnn
  | .sym k => some (symA k)
  | .ins (.constant q) => some (AbsAnn.exact (Annotation.constant q))
  | .ins .parameter => some (AbsAnn.exact Annotation.parameter)
  | .ins (.negate a) => if a<i then some (look a).neg else none
  | .ins (.add a b) => if a<i ∧ b<i then some ((look a).add (look b)) else none
  | .ins (.multiply a b) => if a<i ∧ b<i then some ((look a).mul (look b)) else none
  | .ins (.inverse a) => if a<i ∧ 0<(look a).val.low then some (look a).inv else none

/-- The local check of register `i`. -/
def localOK (symA : Nat → AbsAnn) (look : Nat → AbsAnn) (i : Nat) (si : SInstr) : Bool :=
  match absAt symA look i si with
  | some A => absLeB A (look i)
  | none => false

/-- All local checks from register `i` on. -/
def tableOK (symA : Nat → AbsAnn) (look : Nat → AbsAnn) : Nat → List SInstr → Bool
  | _, [] => true
  | i, si::rest => localOK symA look i si && tableOK symA look (i+1) rest

/-- Prefix invariant: registers `< env.length` are covered by the table. -/
def TableCovers (look : Nat → AbsAnn) (env : List Node) : Prop :=
  ∀ i (h : i<env.length), Covers (look i) (env[i]'h).annotation

theorem tableCovers_get {look : Nat → AbsAnn} {env : List Node} (h : TableCovers look env) {a : Nat}
    (ha : a<env.length) : env[a]?=some (env[a]'ha) ∧ Covers (look a) (env[a]'ha).annotation :=
  ⟨List.getElem?_eq_getElem ha,h a ha⟩

theorem localOK_step (symA : Nat → AbsAnn) (vals : Nat → Rat)
    (hsym : ∀ k, Covers (symA k) (Annotation.constant (vals k))) (look : Nat → AbsAnn)
    (env : List Node) (henv : TableCovers look env) (si : SInstr)
    (hok : localOK symA look env.length si=true) :
    ∃ n, instruction env (si.inst vals)=some n ∧ Covers (look env.length) n.annotation := by
  unfold localOK at hok
  split at hok
  next A hA =>
    have hle := absLeB_sound _ _ hok
    suffices hs : ∃ n, instruction env (si.inst vals)=some n ∧ Covers A n.annotation by
      obtain ⟨n,hn,hc⟩ := hs
      exact ⟨n,hn,covers_mono _ _ _ hc hle⟩
    cases si with
    | sym k =>
      simp only [absAt,Option.some.injEq] at hA; subst hA
      exact ⟨⟨.const (vals k),Annotation.constant (vals k)⟩,rfl,hsym k⟩
    | ins i =>
      cases i with
      | constant q =>
        simp only [absAt,Option.some.injEq] at hA; subst hA
        exact ⟨⟨.const q,Annotation.constant q⟩,rfl,covers_exact _⟩
      | parameter =>
        simp only [absAt,Option.some.injEq] at hA; subst hA
        exact ⟨⟨.param,Annotation.parameter⟩,rfl,covers_exact _⟩
      | negate a =>
        simp only [absAt] at hA
        by_cases h1 : a<env.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hA
          cases Option.some.inj hA
          obtain ⟨hn,hc⟩ := tableCovers_get henv h1
          exact ⟨⟨.neg (env[a]'h1).expression,(env[a]'h1).annotation.neg⟩,
            by simp [SInstr.inst,instruction,hn],covers_neg _ _ hc⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hA; cases hA
      | add a b =>
        simp only [absAt] at hA
        by_cases h1 : a<env.length ∧ b<env.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hA
          cases Option.some.inj hA
          obtain ⟨hn,hc⟩ := tableCovers_get henv h1.1
          obtain ⟨hm,hd⟩ := tableCovers_get henv h1.2
          exact ⟨⟨.add (env[a]'h1.1).expression (env[b]'h1.2).expression,
            (env[a]'h1.1).annotation.add (env[b]'h1.2).annotation⟩,
            by simp [SInstr.inst,instruction,hn,hm],covers_add _ _ _ _ hc hd⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hA; cases hA
      | multiply a b =>
        simp only [absAt] at hA
        by_cases h1 : a<env.length ∧ b<env.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hA
          cases Option.some.inj hA
          obtain ⟨hn,hc⟩ := tableCovers_get henv h1.1
          obtain ⟨hm,hd⟩ := tableCovers_get henv h1.2
          exact ⟨⟨.mul (env[a]'h1.1).expression (env[b]'h1.2).expression,
            (env[a]'h1.1).annotation.mul (env[b]'h1.2).annotation⟩,
            by simp [SInstr.inst,instruction,hn,hm],covers_mul _ _ _ _ hc hd⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hA; cases hA
      | inverse a =>
        simp only [absAt] at hA
        by_cases h1 : a<env.length ∧ 0<(look a).val.low
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hA
          cases Option.some.inj hA
          obtain ⟨hn,hc⟩ := tableCovers_get henv h1.1
          obtain ⟨hz,hi⟩ := covers_inv _ _ hc h1.2
          exact ⟨⟨.inv (env[a]'h1.1).expression,(env[a]'h1.1).annotation.inv⟩,
            by simp [SInstr.inst,instruction,hn,hz],hi⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hA; cases hA
  next => cases hok

theorem tableCovers_append (look : Nat → AbsAnn) (env : List Node) (n : Node)
    (h : TableCovers look env) (hn : Covers (look env.length) n.annotation) :
    TableCovers look (env++[n]) := by
  intro i hi
  rcases Nat.lt_or_ge i env.length with hlt|hge
  · rw [List.getElem_append_left hlt]; exact h i hlt
  · have e : i=env.length := by simp at hi; omega
    subst e
    simp only [List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero]
    exact hn

theorem tableOK_run (symA : Nat → AbsAnn) (vals : Nat → Rat)
    (hsym : ∀ k, Covers (symA k) (Annotation.constant (vals k))) (look : Nat → AbsAnn) :
    ∀ (rest : List SInstr) (env : List Node), TableCovers look env →
      tableOK symA look env.length rest=true →
      ∃ out, run env (rest.map (SInstr.inst vals))=some out ∧ out.length=env.length+rest.length ∧
        TableCovers look out
  | [], env, h, _ => ⟨env,rfl,by simp,h⟩
  | si::rest, env, h, hok => by
    simp only [tableOK,Bool.and_eq_true] at hok
    obtain ⟨n,hn,hc⟩ := localOK_step symA vals hsym look env h si hok.1
    have h' := tableCovers_append look env n h hc
    have hok' : tableOK symA look (env++[n]).length rest=true := by simpa using hok.2
    obtain ⟨out,hr,hl,hcov⟩ := tableOK_run symA vals hsym look rest (env++[n]) h' hok'
    refine ⟨out,by simp [run,hn,hr],by simp at hl ⊢; omega,hcov⟩

/-- **Certificate-table soundness**: a passing table check gives the concrete run, and every
register's actual `annotate` is covered by its table entry. -/
theorem tableOK_annotate (symA : Nat → AbsAnn) (vals : Nat → Rat)
    (hsym : ∀ k, Covers (symA k) (Annotation.constant (vals k))) (look : Nat → AbsAnn)
    (prog : List SInstr) (hok : tableOK symA look 0 prog=true) :
    ∃ out, run [] (prog.map (SInstr.inst vals))=some out ∧ out.length=prog.length ∧
      (∀ i (h : i<out.length), Covers (look i) (out[i]'h).annotation) ∧
      ∀ n, n∈out → annotate n.expression=some n.annotation := by
  obtain ⟨out,hr,hl,hc⟩ := tableOK_run symA vals hsym look prog [] (fun i h => by simp at h) hok
  exact ⟨out,hr,by simpa using hl,hc,run_correct [] _ out (by simp) hr⟩

end ConvexUnfolding.SectionI.Con
