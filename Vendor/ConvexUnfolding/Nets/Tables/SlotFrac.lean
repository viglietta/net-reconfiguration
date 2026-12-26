module

public import ConvexUnfolding.Nets.Canonical.WFrac
public import ConvexUnfolding.Nets.Heights.Quadratic
public import ConvexUnfolding.Nets.Heights.Transition
public import ConvexUnfolding.Util.FastTableBEq

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Plane operations of the slot recurrence in natural-number fractions

The `Q2` operations (`add2`, `sub2`, `scale2`, `dot2`, `det2`, `J2`), `strain`, `gradient` and
`newField` restated on the unnormalized fractions `Frac.Fr`, with lemmas that `Frac.valP` carries
each of them to the rational original. Equal values are tested by cross multiplication (`eqb3`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionJ.Registered.SlotFrac

open ConvexUnfolding.SectionJ.Canonical.Frac
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT

def add2F (a b : FrP) : FrP := (add a.1 b.1, add a.2 b.2)
def sub2F (a b : FrP) : FrP := (sub a.1 b.1, sub a.2 b.2)
def scale2F (c : Fr) (a : FrP) : FrP := (mul c a.1, mul c a.2)
def dot2F (a b : FrP) : Fr := add (mul a.1 b.1) (mul a.2 b.2)
def det2F (a b : FrP) : Fr := sub (mul a.1 b.2) (mul a.2 b.1)
def J2F (a : FrP) : FrP := (neg a.2, a.1)

theorem valP_add2F (a b : FrP) : valP (add2F a b) = add2 (valP a) (valP b) := by
  unfold valP add2F add2; rw [val_add, val_add]

theorem valP_sub2F (a b : FrP) : valP (sub2F a b) = sub2 (valP a) (valP b) := by
  unfold valP sub2F sub2; rw [val_sub, val_sub]

theorem valP_scale2F (c : Fr) (a : FrP) : valP (scale2F c a) = scale2 (val c) (valP a) := by
  unfold valP scale2F scale2; rw [val_mul, val_mul]

theorem val_dot2F (a b : FrP) : val (dot2F a b) = dot2 (valP a) (valP b) := by
  unfold valP dot2F dot2; rw [val_add, val_mul, val_mul]

theorem val_det2F (a b : FrP) : val (det2F a b) = det2 (valP a) (valP b) := by
  unfold valP det2F det2; rw [val_sub, val_mul, val_mul]

theorem valP_J2F (a : FrP) : valP (J2F a) = J2 (valP a) := by
  unfold valP J2F J2; rw [val_neg]

/-- The fraction `1/2`. -/
def halfF : Fr := (1, 0, 1)
/-- The fraction `2`. -/
def twoF : Fr := (2, 0, 0)

theorem val_halfF : val halfF = 1/2 := by
  unfold val halfF toI I.val; rw [Rat.mkRat_eq_div]; rfl

theorem val_twoF : val twoF = 2 := by
  have : twoF = ofInt 2 := rfl
  rw [this, val_int]; rfl

/-- `strain` in fractions. -/
def strainF (g p : FrP) : FrP := scale2F (div (dot2F g p) twoF) g

theorem valP_strainF (g p : FrP) : valP (strainF g p) = strain (valP g) (valP p) := by
  unfold strainF strain; rw [valP_scale2F, val_div, val_dot2F, val_twoF]

/-- `gradient` of the face `(0,1,2)` in fractions. -/
def gradientF (P : Nat → FrP) (H : Nat → Fr) : FrP :=
  let u := sub2F (P 1) (P 0)
  let v := sub2F (P 2) (P 0)
  let d := det2F u v
  let x := sub (H 1) (H 0)
  let y := sub (H 2) (H 0)
  (div (sub (mul x v.2) (mul y u.2)) d, div (sub (mul u.1 y) (mul v.1 x)) d)

theorem valP_gradientF (P : Nat → FrP) (H : Nat → Fr) (P' : Nat → Q2) (H' : Nat → Rat)
    (hP : ∀ k, valP (P k) = P' k) (hH : ∀ k, val (H k) = H' k) :
    valP (gradientF P H) = gradient P' H' (0,1,2) := by
  have hu := valP_sub2F (P 1) (P 0)
  have hv := valP_sub2F (P 2) (P 0)
  rw [hP, hP] at hu hv
  have hd := val_det2F (sub2F (P 1) (P 0)) (sub2F (P 2) (P 0))
  rw [hu, hv] at hd
  have hu1 : val (sub2F (P 1) (P 0)).1 = (sub2 (P' 1) (P' 0)).1 := congrArg Prod.fst hu
  have hu2 : val (sub2F (P 1) (P 0)).2 = (sub2 (P' 1) (P' 0)).2 := congrArg Prod.snd hu
  have hv1 : val (sub2F (P 2) (P 0)).1 = (sub2 (P' 2) (P' 0)).1 := congrArg Prod.fst hv
  have hv2 : val (sub2F (P 2) (P 0)).2 = (sub2 (P' 2) (P' 0)).2 := congrArg Prod.snd hv
  unfold gradientF gradient valP
  simp only [val_div, val_sub, val_mul, hd, hH, hu1, hu2, hv1, hv2]

/-- A field record `(a, b)` in fractions. -/
abbrev FrF := Fr × FrP

def val3 (x : FrF) : Rat × Q2 := (val x.1, valP x.2)

def eqb3 (x y : FrF) : Bool := eqb x.1 y.1 && eqbP x.2 y.2

theorem eqb3_eq (x y : FrF) : eqb3 x y = decide (val3 x = val3 y) := by
  unfold eqb3 val3
  rw [eqb_eq, eqbP_eq, ← Bool.decide_and]
  exact decide_eq_decide.mpr ⟨fun ⟨h1, h2⟩ => by rw [h1, h2],
    fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- `newField` in fractions. -/
def newFieldF (uf : FrP → FrP) (cs : Nat → FrP → FrP) (lp : Nat → FrP) (gab : Nat × Nat × Nat) : FrF :=
  let e := sub2F (lp gab.2.2) (lp gab.2.1)
  let w := sub2F (sub2F (uf (lp gab.2.2)) (uf (lp gab.2.1))) (cs gab.1 e)
  let a := div (dot2F w (J2F e)) (dot2F e e)
  (a, sub2F (sub2F (uf (lp gab.2.1)) (cs gab.1 (lp gab.2.1))) (scale2F a (J2F (lp gab.2.1))))

theorem val3_newFieldF (uf : FrP → FrP) (cs : Nat → FrP → FrP) (lp : Nat → FrP) (gab : Nat × Nat × Nat)
    (uf' : Q2 → Q2) (cs' : Nat → Q2 → Q2) (lp' : Nat → Q2)
    (hu : ∀ p, valP (uf p) = uf' (valP p)) (hc : ∀ q p, valP (cs q p) = cs' q (valP p))
    (hl : ∀ k, valP (lp k) = lp' k) :
    val3 (newFieldF uf cs lp gab) = newField uf' cs' lp' gab := by
  unfold newFieldF newField val3
  simp only [valP_sub2F, valP_scale2F, val_div, val_dot2F, valP_J2F, hu, hc, hl]

/-! ## Tables of field records -/

def zeroF : FrF := (zero, zeroP)

/-- A field record written as source literals (see `Frac.ratQ`). -/
noncomputable def ratF (x : FrF) : Rat × Q2 := (ratQ x.1, ratP x.2)

theorem val3_eq_ratF (x : FrF) : val3 x = ratF x := by
  unfold val3 ratF; rw [val_eq_ratQ, valP_eq_ratP]

theorem val3_zeroF : val3 zeroF = ((0 : Rat), ((0 : Rat), (0 : Rat))) := by
  unfold val3 zeroF; rw [val_zero, valP_zeroP]

/-- Equality of field records of natural numbers for `FastTable.beqT`. -/
def eqFrF (a b : FrF) : Bool := FastTable.eqNat3 a.1 b.1 && FastTable.eqNat33 a.2 b.2

theorem eqFrF_sound (a b : FrF) (h : eqFrF a b = true) : a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have h' : (FastTable.eqNat3 a1 b1 && FastTable.eqNat33 a2 b2) = true := h
  rw [Bool.and_eq_true] at h'
  rw [FastTable.eqNat3_sound _ _ h'.1, FastTable.eqNat33_sound _ _ h'.2]

theorem getD2_ratF (L : List (List FrF)) (a b : Nat) :
    val3 ((L.getD a []).getD b zeroF) = ((L.map (List.map ratF)).getD a []).getD b (0,(0,0)) := by
  have h : (L.map (List.map ratF)).getD a [] = (L.getD a []).map ratF := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases L[a]? <;> rfl
  rw [h]
  generalize L.getD a [] = l
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[b]? with
  | none => exact val3_zeroF
  | some q => exact val3_eq_ratF q

end ConvexUnfolding.SectionJ.Registered.SlotFrac
