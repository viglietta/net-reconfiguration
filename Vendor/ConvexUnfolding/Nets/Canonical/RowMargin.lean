module

public import ConvexUnfolding.Nets.Tables.CapSlotSum
public import ConvexUnfolding.Nets.PropW.BoxCert
public import ConvexUnfolding.Nets.Canonical.X1Flat

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A sound signed-margin checker for canonical nominal rows

Nine coefficients represent the constant, four linear terms and four
squares. Four zero checks and the inherited RowPoly checker certify a
uniform signed margin at the actual baseline box. Coefficients are derived
from the checked vertex-slot family in the subsequent concrete checks.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Registered

def scalarSum : Nat → (Nat → Rat) → Rat
  | 0,_ => 0
  | n+1,f => scalarSum n f+f n

def rowSlot (V : Nat → Nat → Nat → Q2) (f g : Nat) (r : Row) (s : Nat) : Rat :=
  det2 r.2.2 (sub2 (V s g r.2.1) (V s f r.1))

def slotRowValue (C t : Nat → Rat) : Rat := scalarSum 9 (fun s => slotWeight t s*C s)

theorem det_sub_sum (a : Q2) (U V : Nat → Q2) : ∀ n,
    det2 a (sub2 (sumPoint n U) (sumPoint n V))=
      scalarSum n (fun s => det2 a (sub2 (U s) (V s)))
  | 0 => by simp only [sumPoint,scalarSum,sub2,det2]; grind
  | n+1 => by
    simp only [sumPoint,scalarSum]
    have he : sub2 (add2 (sumPoint n U) (U n)) (add2 (sumPoint n V) (V n))=
        add2 (sub2 (sumPoint n U) (sumPoint n V)) (sub2 (U n) (V n)) := by
      apply Prod.ext <;> simp only [sub2,add2] <;> grind
    rw [he]
    have hd : ∀ b c : Q2, det2 a (add2 b c)=det2 a b+det2 a c := by
      intro b c
      simp only [det2,add2]
      grind
    rw [hd,det_sub_sum a U V n]

theorem scalarSum_congr (f g : Nat → Rat) : ∀ n,
    (∀ s, s<n → f s=g s) → scalarSum n f=scalarSum n g
  | 0,_ => rfl
  | n+1,h => by
    rw [scalarSum,scalarSum,scalarSum_congr f g n (fun s hs => h s (by omega)),h n (by omega)]

theorem row_from_vertex_slots (V : Nat → Nat → Nat → Q2) (t : Nat → Rat)
    (f g : Nat) (r : Row) :
    det2 r.2.2 (sub2
      (sumPoint 9 (fun s => scale2 (slotWeight t s) (V s g r.2.1)))
      (sumPoint 9 (fun s => scale2 (slotWeight t s) (V s f r.1))))=
        slotRowValue (rowSlot V f g r) t := by
  rw [det_sub_sum]
  apply scalarSum_congr
  intro s _
  simp only [rowSlot,sub2,scale2,det2]
  grind

def rowSign (positive : Bool) : Rat := if positive then 1 else -1

def signedPoly (C : Nat → Rat) (positive : Bool) : PropW.RowPoly :=
  ⟨rowSign positive*C 0,rowSign positive*C 5,rowSign positive*C 6,
    rowSign positive*C 7,rowSign positive*C 8,0⟩

def rowMarginCheck (C : Nat → Rat) (positive : Bool) : Bool :=
  (List.range 4).all (fun j => decide (C (j+1)=0)) && PropW.rowCertOK (signedPoly C positive)

theorem signedPoly_eval (C t : Nat → Rat) (positive : Bool) (Wv : Rat)
    (hl : (List.range 4).all (fun j => decide (C (j+1)=0))=true) :
    (signedPoly C positive).eval (t 0) (t 1) (t 2) (t 3) Wv=
      rowSign positive*slotRowValue C t := by
  have hh : ∀ j, j<4 → C (j+1)=0 := by
    intro j hj
    exact of_decide_eq_true (List.all_eq_true.mp hl j (List.mem_range.mpr hj))
  have h1 := hh 0 (by decide)
  have h2 := hh 1 (by decide)
  have h3 := hh 2 (by decide)
  have h4 := hh 3 (by decide)
  simp only [slotRowValue,scalarSum,slotWeight,signedPoly,PropW.RowPoly.eval,
    h1,h2,h3,h4]
  grind

def boxParameter (N T j : Nat) : Rat :=
  if j=0 then (Con.boxPoint N T).1
  else if j=1 then (Con.boxPoint N T).2.1
  else if j=2 then (Con.boxPoint N T).2.2.1
  else if j=3 then 1/(T:Rat) else 0

def rowMargin (T : Nat) : Rat := PropW.muC*(1/(T:Rat)*(1/(T:Rat)))

theorem rowMargin_pos (T : Nat) (hT : 1≤T) : 0<rowMargin T := by
  have ht : (0:Rat)<(T:Rat) := Rat.natCast_pos.mpr (by omega)
  have hi : (0:Rat)<1/(T:Rat) := SectionC.CircuitBounds.inverse_positive _ ht
  exact Rat.mul_pos (by decide +kernel : 0<PropW.muC) (Rat.mul_pos hi hi)

theorem rowMarginCheck_sound (C : Nat → Rat) (positive : Bool)
    (hc : rowMarginCheck C positive=true) (N T : Nat) (hT : 1≤T) :
    rowMargin T≤rowSign positive*slotRowValue C (boxParameter N T) := by
  have hc' := hc
  simp only [rowMarginCheck,Bool.and_eq_true] at hc'
  have he : 0≤ReliefSelection.eta T := Rat.le_of_lt (PropW.eta_pos T hT)
  have hW : PropW.WWindow T (3*ReliefSelection.nu) := by
    refine ⟨?_,Rat.le_refl⟩
    have hm := Rat.mul_nonneg (by decide +kernel : (0:Rat)≤256/1000000) he
    grind
  have hb := PropW.rowCert_sound_actual (signedPoly C positive) hc'.2 N T hT _ hW
  have hp := signedPoly_eval C (boxParameter N T) positive (3*ReliefSelection.nu) hc'.1
  change (signedPoly C positive).eval (Con.boxPoint N T).1 (Con.boxPoint N T).2.1
    (Con.boxPoint N T).2.2.1 (1/(T:Rat)) (3*ReliefSelection.nu)=_ at hp
  rw [hp] at hb
  exact hb

def checkedSign (C : Nat → Rat) : Option Bool :=
  if rowMarginCheck C true then some true
  else if rowMarginCheck C false then some false else none

theorem checkedSign_sound (C : Nat → Rat) (b : Bool) (hb : checkedSign C=some b) :
    rowMarginCheck C b=true := by
  unfold checkedSign at hb
  split at hb
  · rename_i hc
    have he := Option.some.inj hb
    rw [←he]
    exact hc
  · split at hb
    · rename_i hc
      have he := Option.some.inj hb
      rw [←he]
      exact hc
    · cases hb

theorem checkedSign_nonzero (C : Nat → Rat) (hs : (checkedSign C).isSome=true)
    (N T : Nat) (hT : 1≤T) : slotRowValue C (boxParameter N T)≠0 := by
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hs
  have hl := rowMarginCheck_sound C b (checkedSign_sound C b hb) N T hT
  have hp := rowMargin_pos T hT
  intro hz
  rw [hz,Rat.mul_zero] at hl
  grind

theorem checkedSign_positive (C : Nat → Rat) (hs : checkedSign C=some true)
    (N T : Nat) (hT : 1≤T) : 0<slotRowValue C (boxParameter N T) := by
  have hl := rowMarginCheck_sound C true (checkedSign_sound C true hs) N T hT
  have hp := rowMargin_pos T hT
  change rowMargin T≤1*slotRowValue C (boxParameter N T) at hl
  grind

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.rowMarginCheck_sound
#print axioms ConvexUnfolding.SectionJ.Canonical.row_from_vertex_slots
