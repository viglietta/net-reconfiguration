module

public import ConvexUnfolding.Nets.Canonical.FieldWitness
public import ConvexUnfolding.Util.FastTable

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Unnormalized fractions for kernel evaluation

A pair `(n, e) : Int × Nat` stands for the rational `n / (e+1)` (`val`). Sums, differences
and products of such pairs are formed without a gcd, so the kernel evaluates them with a few
`Nat`/`Int` operations, and two pairs are compared by cross multiplication (`eqb`, `leb`).
Every operation is proved to commute with `val`, so a Boolean check written with these pairs
equals the same check written with `Rat`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionJ.Canonical.Frac

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW

/-! ## Integer fractions

`I.Fr` pairs `(n, e) : Int × Nat` stand for `n / (e+1)`; they give the meaning of the
natural-number fractions below. -/

namespace I

/-- `(n, e)` stands for `n / (e+1)`. -/
abbrev Fr := Int × Nat

/-- The rational a pair stands for. -/
def val (x : Fr) : Rat := mkRat x.1 (x.2+1)

def ofRat (q : Rat) : Fr := (q.num, q.den - 1)
def zero : Fr := (0, 0)
def add (x y : Fr) : Fr :=
  if x.2 = y.2 then (x.1 + y.1, x.2)
  else (x.1 * ((y.2+1 : Nat) : Int) + y.1 * ((x.2+1 : Nat) : Int), (x.2+1)*(y.2+1) - 1)
def neg (x : Fr) : Fr := (-x.1, x.2)
def sub (x y : Fr) : Fr :=
  if x.2 = y.2 then (x.1 - y.1, x.2)
  else (x.1 * ((y.2+1 : Nat) : Int) - y.1 * ((x.2+1 : Nat) : Int), (x.2+1)*(y.2+1) - 1)
def mul (x y : Fr) : Fr := (x.1 * y.1, (x.2+1)*(y.2+1) - 1)
def inv (x : Fr) : Fr := (x.1.sign * ((x.2+1 : Nat) : Int), x.1.natAbs - 1)
def div (x y : Fr) : Fr := mul x (inv y)
def eqb (x y : Fr) : Bool := decide (x.1 * ((y.2+1 : Nat) : Int) = y.1 * ((x.2+1 : Nat) : Int))
def leb (x y : Fr) : Bool := decide (x.1 * ((y.2+1 : Nat) : Int) ≤ y.1 * ((x.2+1 : Nat) : Int))

theorem succ_mul_succ (a b : Nat) : (a+1)*(b+1) - 1 + 1 = (a+1)*(b+1) :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b))

theorem val_int (n : Int) : val (n, 0) = (n : Rat) := by
  show mkRat n (0+1) = (n : Rat)
  exact Rat.mkRat_self (n : Rat)

theorem val_zero : val zero = 0 := by
  unfold val zero; exact Rat.zero_mkRat _

theorem val_ofRat (q : Rat) : val (ofRat q) = q := by
  unfold val ofRat
  rw [Nat.sub_add_cancel q.den_pos]
  exact Rat.mkRat_self q

theorem val_add (x y : Fr) : val (add x y) = val x + val y := by
  obtain ⟨a, e⟩ := x
  obtain ⟨b, f⟩ := y
  unfold add val
  dsimp only
  split
  · next h =>
    subst h
    rw [Rat.mkRat_add_mkRat _ _ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _), ← Int.add_mul,
      Rat.mkRat_mul_right (Nat.succ_ne_zero _)]
  · rw [succ_mul_succ, Rat.mkRat_add_mkRat _ _ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)]

theorem val_neg (x : Fr) : val (neg x) = -val x := (Rat.neg_mkRat _ _).symm

theorem sub_eq (x y : Fr) : sub x y = add x (neg y) := by
  unfold sub add neg
  split <;> simp only [Int.sub_eq_add_neg, Int.neg_mul]

theorem val_sub (x y : Fr) : val (sub x y) = val x - val y := by
  rw [sub_eq, val_add, val_neg, Rat.sub_eq_add_neg]

theorem val_mul (x y : Fr) : val (mul x y) = val x * val y := by
  unfold mul val
  dsimp only
  rw [succ_mul_succ, Rat.mkRat_mul_mkRat]

theorem val_inv (x : Fr) : val (inv x) = (val x)⁻¹ := by
  obtain ⟨n, e⟩ := x
  unfold inv val
  dsimp only
  rw [← Rat.divInt_ofNat n (e+1), Rat.inv_divInt]
  cases n with
  | ofNat k =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 : Int.sign (Int.ofNat (k+1)) = 1 := rfl
      have h2 : (Int.ofNat (k+1)).natAbs - 1 + 1 = k+1 := rfl
      rw [h1, h2, Int.one_mul, show Int.ofNat (k+1) = ((k+1 : Nat) : Int) from rfl, Rat.divInt_ofNat]
  | negSucc k =>
    have h1 : Int.sign (Int.negSucc k) = -1 := rfl
    have h2 : (Int.negSucc k).natAbs - 1 + 1 = k+1 := rfl
    have h3 : Int.negSucc k = -((k+1 : Nat) : Int) := rfl
    rw [h1, h2, h3, Rat.divInt_neg', Rat.divInt_ofNat, Int.neg_one_mul]

theorem val_div (x y : Fr) : val (div x y) = val x / val y := by
  rw [div, val_mul, val_inv, Rat.div_def]

theorem eqb_eq (x y : Fr) : eqb x y = decide (val x = val y) := by
  unfold eqb val
  exact decide_eq_decide.mpr (Rat.mkRat_eq_iff (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)).symm

theorem leb_eq (x y : Fr) : leb x y = decide (val x ≤ val y) := by
  obtain ⟨a, e⟩ := x
  obtain ⟨b, f⟩ := y
  unfold leb val
  dsimp only
  apply decide_eq_decide.mpr
  rw [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.neg_mkRat,
    Rat.mkRat_add_mkRat _ _ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _), ← Rat.divInt_ofNat,
    Rat.divInt_nonneg_iff_of_pos_right (Int.natCast_pos.mpr (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))),
    Int.neg_mul, ← Int.sub_eq_add_neg, Int.sub_nonneg]

end I

/-! ## Natural-number fractions

A triple `(p, q, e)` stands for `(p - q) / (e+1)`. All operations are written with `Nat.add`,
`Nat.mul`, `Nat.sub`, `Nat.beq` and `Nat.ble`, which the kernel evaluates on literals directly. -/

/-- `(p, q, e)` stands for `(p - q) / (e+1)`. -/
abbrev Fr := Nat × Nat × Nat

def toI (x : Fr) : I.Fr := ((x.1 : Int) - (x.2.1 : Int), x.2.2)
def val (x : Fr) : Rat := I.val (toI x)

def ofInt (n : Int) : Fr := (n.toNat, (-n).toNat, 0)
def ofRat (q : Rat) : Fr := (q.num.toNat, (-q.num).toNat, q.den - 1)
def zero : Fr := (0, 0, 0)
def add (x y : Fr) : Fr :=
  bif Nat.beq x.2.2 y.2.2 then
    (Nat.sub (Nat.add x.1 y.1) (Nat.add x.2.1 y.2.1), Nat.sub (Nat.add x.2.1 y.2.1) (Nat.add x.1 y.1), x.2.2)
  else
    (Nat.sub (Nat.add (Nat.mul x.1 (Nat.add y.2.2 1)) (Nat.mul y.1 (Nat.add x.2.2 1)))
        (Nat.add (Nat.mul x.2.1 (Nat.add y.2.2 1)) (Nat.mul y.2.1 (Nat.add x.2.2 1))),
      Nat.sub (Nat.add (Nat.mul x.2.1 (Nat.add y.2.2 1)) (Nat.mul y.2.1 (Nat.add x.2.2 1)))
        (Nat.add (Nat.mul x.1 (Nat.add y.2.2 1)) (Nat.mul y.1 (Nat.add x.2.2 1))),
      Nat.add (Nat.add (Nat.mul x.2.2 y.2.2) x.2.2) y.2.2)
def neg (x : Fr) : Fr := (x.2.1, x.1, x.2.2)
def sub (x y : Fr) : Fr := add x (neg y)
def mul (x y : Fr) : Fr :=
  (Nat.add (Nat.mul x.1 y.1) (Nat.mul x.2.1 y.2.1), Nat.add (Nat.mul x.1 y.2.1) (Nat.mul x.2.1 y.1),
    Nat.add (Nat.add (Nat.mul x.2.2 y.2.2) x.2.2) y.2.2)
def inv (x : Fr) : Fr :=
  bif Nat.beq (Nat.sub x.1 x.2.1) 0 then
    (bif Nat.beq (Nat.sub x.2.1 x.1) 0 then (0, 0, 0) else (0, Nat.add x.2.2 1, Nat.sub (Nat.sub x.2.1 x.1) 1))
  else (Nat.add x.2.2 1, 0, Nat.sub (Nat.sub x.1 x.2.1) 1)
def div (x y : Fr) : Fr := mul x (inv y)
def eqb (x y : Fr) : Bool :=
  Nat.beq (Nat.add (Nat.mul x.1 (Nat.add y.2.2 1)) (Nat.mul y.2.1 (Nat.add x.2.2 1)))
    (Nat.add (Nat.mul y.1 (Nat.add x.2.2 1)) (Nat.mul x.2.1 (Nat.add y.2.2 1)))
def leb (x y : Fr) : Bool :=
  Nat.ble (Nat.add (Nat.mul x.1 (Nat.add y.2.2 1)) (Nat.mul y.2.1 (Nat.add x.2.2 1)))
    (Nat.add (Nat.mul y.1 (Nat.add x.2.2 1)) (Nat.mul x.2.1 (Nat.add y.2.2 1)))

theorem cast_tsub (a b : Nat) : ((a - b : Nat) : Int) - ((b - a : Nat) : Int) = (a : Int) - b := by
  omega

theorem toI_add (x y : Fr) : toI (add x y) = I.add (toI x) (toI y) := by
  obtain ⟨p, q, e⟩ := x
  obtain ⟨p', q', f⟩ := y
  unfold add I.add toI
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  cases h : Nat.beq e f
  · have hne : e ≠ f := fun he => by simp [he] at h
    simp only [Bool.cond_false, hne, ↓reduceIte, Prod.mk.injEq]
    constructor
    · rw [cast_tsub]
      push_cast
      grind
    · grind
  · have he : e = f := Nat.eq_of_beq_eq_true h
    subst he
    simp only [Bool.cond_true, ↓reduceIte, Prod.mk.injEq, and_true]
    rw [cast_tsub]
    push_cast
    grind

theorem val_add (x y : Fr) : val (add x y) = val x + val y := by
  unfold val; rw [toI_add, I.val_add]

theorem val_neg (x : Fr) : val (neg x) = -val x := by
  unfold val neg toI
  rw [← I.val_neg]; unfold I.neg; dsimp only; rw [Int.neg_sub]

theorem val_sub (x y : Fr) : val (sub x y) = val x - val y := by
  unfold sub; rw [val_add, val_neg, Rat.sub_eq_add_neg]

theorem val_mul (x y : Fr) : val (mul x y) = val x * val y := by
  unfold val
  rw [← I.val_mul]
  obtain ⟨p, q, e⟩ := x
  obtain ⟨p', q', f⟩ := y
  unfold mul I.mul toI
  simp only [Nat.add_eq, Nat.mul_eq]
  have h1 : (e+1)*(f+1) - 1 = e*f + e + f := by grind
  rw [h1]
  congr 2
  push_cast
  grind

theorem val_inv (x : Fr) : val (inv x) = (val x)⁻¹ := by
  unfold val
  rw [← I.val_inv]
  obtain ⟨p, q, e⟩ := x
  unfold inv I.inv toI
  simp only [Nat.add_eq, Nat.sub_eq]
  cases h1 : Nat.beq (p - q) 0
  · have hpq : q < p := by have := Nat.ne_of_beq_eq_false h1; omega
    simp only [Bool.cond_false]
    have hs : ((p : Int) - q).sign = 1 := Int.sign_eq_one_of_pos (by omega)
    have ha : ((p : Int) - q).natAbs - 1 = p - q - 1 := by omega
    rw [hs, ha]
    simp
  · have hpq : p ≤ q := by have := Nat.eq_of_beq_eq_true h1; omega
    simp only [Bool.cond_true]
    cases h2 : Nat.beq (q - p) 0
    · have hqp : p < q := by have := Nat.ne_of_beq_eq_false h2; omega
      simp only [Bool.cond_false]
      have hs : ((p : Int) - q).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
      have ha : ((p : Int) - q).natAbs - 1 = q - p - 1 := by omega
      rw [hs, ha]
      simp
    · have hqp : p = q := by have := Nat.eq_of_beq_eq_true h2; omega
      subst hqp
      simp

theorem val_div (x y : Fr) : val (div x y) = val x / val y := by
  rw [div, val_mul, val_inv, Rat.div_def]

theorem eqb_eq (x y : Fr) : eqb x y = decide (val x = val y) := by
  unfold val
  rw [← I.eqb_eq]
  obtain ⟨p, q, e⟩ := x
  obtain ⟨p', q', f⟩ := y
  unfold eqb I.eqb toI
  simp only [Nat.add_eq, Nat.mul_eq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  constructor
  · intro h
    have h' := congrArg (fun n : Nat => (n : Int)) (Nat.eq_of_beq_eq_true h)
    simp only [Int.natCast_add, Int.natCast_mul] at h'
    grind
  · intro h
    have : ((p * (f + 1) + q' * (e + 1) : Nat) : Int) = ((p' * (e + 1) + q * (f + 1) : Nat) : Int) := by
      push_cast; grind
    rw [Int.ofNat.inj this]
    exact Nat.beq_refl _

theorem leb_eq (x y : Fr) : leb x y = decide (val x ≤ val y) := by
  unfold val
  rw [← I.leb_eq]
  obtain ⟨p, q, e⟩ := x
  obtain ⟨p', q', f⟩ := y
  unfold leb I.leb toI
  simp only [Nat.add_eq, Nat.mul_eq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  constructor
  · intro h
    have h' : ((p * (f + 1) + q' * (e + 1) : Nat) : Int) ≤ ((p' * (e + 1) + q * (f + 1) : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.le_of_ble_eq_true h)
    push_cast at h'
    grind
  · intro h
    have : ((p * (f + 1) + q' * (e + 1) : Nat) : Int) ≤ ((p' * (e + 1) + q * (f + 1) : Nat) : Int) := by
      push_cast; grind
    exact Nat.ble_eq_true_of_le (Int.ofNat_le.mp this)

theorem val_int (n : Int) : val (ofInt n) = (n : Rat) := by
  unfold val ofInt toI
  dsimp only
  rw [show ((n.toNat : Nat) : Int) - (((-n).toNat : Nat) : Int) = n by omega]
  exact I.val_int n

theorem val_zero : val zero = 0 := by
  unfold val zero toI
  exact Rat.zero_mkRat _

theorem val_ofRat (q : Rat) : val (ofRat q) = q := by
  unfold val ofRat toI
  dsimp only
  rw [show ((q.num.toNat : Nat) : Int) - (((-q.num).toNat : Nat) : Int) = q.num by omega]
  exact I.val_ofRat q

/-! ## Points -/

abbrev FrP := Fr × Fr

def valP (p : FrP) : Point Rat := (val p.1, val p.2)
def ofRatP (p : Point Rat) : FrP := (ofRat p.1, ofRat p.2)
def zeroP : FrP := (zero, zero)
def addP (p q : FrP) : FrP := (add p.1 q.1, add p.2 q.2)
def subP (p q : FrP) : FrP := (sub p.1 q.1, sub p.2 q.2)
/-- Complex product, as `cmul`. -/
def cmulP (w u : FrP) : FrP := (sub (mul w.1 u.1) (mul w.2 u.2), add (mul w.1 u.2) (mul w.2 u.1))
def eqbP (p q : FrP) : Bool := eqb p.1 q.1 && eqb p.2 q.2

theorem valP_ofRatP (p : Point Rat) : valP (ofRatP p) = p := by
  unfold valP ofRatP; rw [val_ofRat, val_ofRat]

theorem valP_zeroP : valP zeroP = ((0 : Rat), (0 : Rat)) := by
  unfold valP zeroP; rw [val_zero]

theorem valP_addP (p q : FrP) : valP (addP p q) = PlaneRigidity.add (valP p) (valP q) := by
  unfold valP addP; rw [val_add, val_add]; rfl

theorem valP_subP (p q : FrP) : valP (subP p q) = PlaneRigidity.sub (valP p) (valP q) := by
  unfold valP subP; rw [val_sub, val_sub]; rfl

theorem valP_cmulP (w u : FrP) : valP (cmulP w u) = cmul (valP w) (valP u) := by
  unfold valP cmulP; rw [val_sub, val_add, val_mul, val_mul, val_mul, val_mul]; rfl

theorem eqbP_eq (p q : FrP) : eqbP p q = decide (valP p = valP q) := by
  unfold eqbP valP
  rw [eqb_eq, eqb_eq, ← Bool.decide_and]
  exact decide_eq_decide.mpr ⟨fun ⟨h1, h2⟩ => by rw [h1, h2],
    fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-! ## Tables -/

theorem lkc_ofChunks {α : Type} (c : Nat) (d : α) (t : List (List α)) (i : Nat) :
    FastTable.lkc c d (FastTable.ofChunks t) i = (t.getD (i / c) []).getD (i % c) d := by
  unfold FastTable.lkc FastTable.ofChunks
  rw [FastTable.get_ofList]
  have : (t.map FastTable.ofList).getD (i / c) FastTable.Tree.e = FastTable.ofList (t.getD (i / c) []) := by
    rw [FastTable.getD_eq, FastTable.getD_eq, List.getElem?_map]
    cases t[i / c]? <;> rfl
  rw [this, FastTable.get_ofList]

/-- The rational `(p - q)/(e+1)` written as a source literal is written (`n`, `n/d`, `-n`, `-n/d`).
The cases are selected by `Bool.rec` on `Nat.beq`, so that after unfolding `ratQ` the kernel
compares it with an elaborated literal argument by argument, without arithmetic. -/
noncomputable def ratQ (x : Fr) : Rat :=
  Bool.rec (motive := fun _ => Rat)
    (Bool.rec (motive := fun _ => Rat) (val x)
      (Bool.rec (motive := fun _ => Rat) (-(OfNat.ofNat x.2.1 : Rat) / (OfNat.ofNat (x.2.2+1) : Rat))
        (-(OfNat.ofNat x.2.1 : Rat)) (Nat.beq x.2.2 0))
      (Nat.beq x.1 0))
    (Bool.rec (motive := fun _ => Rat) ((OfNat.ofNat x.1 : Rat) / (OfNat.ofNat (x.2.2+1) : Rat))
      (OfNat.ofNat x.1 : Rat) (Nat.beq x.2.2 0))
    (Nat.beq x.2.1 0)

/-- `ratQ` with `if`. -/
def ratQ' (x : Fr) : Rat :=
  if x.2.1 = 0 then
    (if x.2.2 = 0 then (OfNat.ofNat x.1 : Rat) else (OfNat.ofNat x.1 : Rat) / (OfNat.ofNat (x.2.2+1) : Rat))
  else if x.1 = 0 then
    (if x.2.2 = 0 then -(OfNat.ofNat x.2.1 : Rat) else -(OfNat.ofNat x.2.1 : Rat) / (OfNat.ofNat (x.2.2+1) : Rat))
  else val x

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ratQ_eq (x : Fr) : ratQ x = ratQ' x := by
  obtain ⟨p, q, e⟩ := x
  unfold ratQ ratQ'
  dsimp only
  by_cases hq : q = 0
  · subst hq
    by_cases he : e = 0
    · subst he; rfl
    · rw [beq_false he, if_neg he]; rfl
  · rw [beq_false hq, if_neg hq]
    by_cases hp : p = 0
    · subst hp
      by_cases he : e = 0
      · subst he; rfl
      · rw [beq_false he, if_neg he]; rfl
    · rw [beq_false hp, if_neg hp]

noncomputable def ratP (p : FrP) : Point Rat := (ratQ p.1, ratQ p.2)

theorem val_eq_ratQ (x : Fr) : val x = ratQ x := by
  rw [ratQ_eq]
  obtain ⟨p, q, e⟩ := x
  have hv : val (p, q, e) = (((p:Int) - (q:Int) : Int) : Rat) / ((e+1 : Nat) : Rat) := by
    unfold val toI I.val; exact Rat.mkRat_eq_div _ _
  have hn : ∀ n : Nat, (OfNat.ofNat n : Rat) = ((n : Nat) : Rat) := fun n => rfl
  unfold ratQ'
  dsimp only
  by_cases hq : q = 0
  · subst hq
    by_cases he : e = 0
    · subst he
      simp only [↓reduceIte]
      show I.val ((p:Int) - ((0:Nat):Int), 0) = _
      rw [I.val_int, show ((p:Int) - ((0:Nat):Int)) = (p : Int) by omega, Rat.intCast_natCast]; rfl
    · simp only [↓reduceIte, he, hv, hn]; simp [Rat.intCast_natCast]
  · by_cases hp : p = 0
    · subst hp
      by_cases he : e = 0
      · subst he
        simp only [↓reduceIte, hq]
        show I.val (((0:Nat):Int) - (q:Int), 0) = _
        rw [I.val_int, show (((0:Nat):Int) - (q:Int)) = -(q : Int) by omega, Rat.intCast_neg,
          Rat.intCast_natCast]; rfl
      · simp only [↓reduceIte, hq, he, hv, hn]; simp [Rat.intCast_natCast]
    · simp only [hq, hp, ↓reduceIte]

theorem valP_eq_ratP (p : FrP) : valP p = ratP p := by
  unfold valP ratP; rw [val_eq_ratQ, val_eq_ratQ]

theorem getD2_ratP (L : List (List FrP)) (a b : Nat) :
    valP ((L.getD a []).getD b zeroP) = ((L.map (List.map ratP)).getD a []).getD b (0,0) := by
  have h : (L.map (List.map ratP)).getD a [] = (L.getD a []).map ratP := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[a]? <;> rfl
  rw [h]
  generalize L.getD a [] = l
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[b]? with
  | none => exact valP_zeroP
  | some q => exact valP_eq_ratP q

theorem getD_ofRatP (l : List (Point Rat)) (b : Nat) :
    valP ((l.map ofRatP).getD b zeroP) = l.getD b (0,0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[b]? with
  | none => exact valP_zeroP
  | some q => exact valP_ofRatP q

theorem getD2_ofRatP (L : List (List (Point Rat))) (a b : Nat) :
    valP (((L.map (List.map ofRatP)).getD a []).getD b zeroP) = (L.getD a []).getD b (0,0) := by
  have h : (L.map (List.map ofRatP)).getD a [] = (L.getD a []).map ofRatP := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[a]? <;> rfl
  rw [h, getD_ofRatP]

end ConvexUnfolding.SectionJ.Canonical.Frac
