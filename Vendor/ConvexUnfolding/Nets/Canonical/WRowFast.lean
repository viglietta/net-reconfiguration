module

public import ConvexUnfolding.Nets.Canonical.RowWitness
public import ConvexUnfolding.Nets.Canonical.WFieldFast
public import ConvexUnfolding.Nets.PropW.TreeDataT
public import ConvexUnfolding.Nets.Canonical.WSourceMass

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Row tests of the W slot tables in unnormalized fractions

`boundedRowTestF` is `boundedRowTest` with the row value computed in natural-number fractions
(`Frac.Fr`) from a fraction-valued field table, and `etaRecF` reads the eta records from the
indexed table `etAT`. `etaBlock_eq` rewrites a block of eta-row tests into this form.
-/

@[expose] public section

namespace ConvexUnfolding.SectionJ.Canonical.Frac

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionJ.Canonical

noncomputable section

def compRowF (E dE w dW : FrP) : Fr := add (pdetF dE w) (pdetF E dW)

def rowValF (fc : Nat → Tri3) (U : Nat → Nat → FrP) (a b i j afb k sg : Nat) : Fr :=
  let r := compRowF (subP (cptF fc (if afb = 0 then a else b) ((k+1)%3)) (cptF fc (if afb = 0 then a else b) k))
      (subP (U (if afb = 0 then a else b) ((k+1)%3)) (U (if afb = 0 then a else b) k))
      (subP (cptF fc b j) (cptF fc a i)) (subP (U b j) (U a i))
  if sg = 1 then r else neg r

def rowCF (fc : Nat → Tri3) (U : Nat → Nat → FrP) (c : Nat) : Fr :=
  rowValF fc U (dA c) (dB c) (dI c) (dJ c) (dAf c) (dK c) (dSg c)

def slotTestF (σ : Nat) (v lo : Fr) : Bool := if isLin σ then eqb v zero else leb lo v

def boundedRowTestF (fc : Nat → Tri3) (U : Nat → Nat → FrP) (n slot c : Nat) (lo : Fr) : Bool :=
  decide (dA c < n) && decide (dB c < n) && slotTestF slot (rowCF fc U c) lo

/-- The lower bound `etaLo e σ` as a fraction. -/
def etaLoF (e : EtaRec) (σ : Nat) : Fr :=
  ((etaM e σ).toNat, (-etaM e σ).toNat, Nat.sub (Nat.pow 2 e.2.1) 1)

/-- `etaRec` read from the indexed table `etAT`. -/
def etaRecF (e : Nat) : EtaRec :=
  (FastTable.lk2 0 etAT (8*e), FastTable.lk2 0 etAT (8*e+1), zz (FastTable.lk2 0 etAT (8*e+2)),
   zz (FastTable.lk2 0 etAT (8*e+3)), zz (FastTable.lk2 0 etAT (8*e+4)),
   zz (FastTable.lk2 0 etAT (8*e+5)), zz (FastTable.lk2 0 etAT (8*e+6)), zz (FastTable.lk2 0 etAT (8*e+7)))

theorem etaRecF_eq : etaRecF = etaRec := by
  funext e
  unfold etaRecF etaRec
  simp only [etAT_eq, FastTable.lk2_ofChunks]
  rfl

theorem val_compRowF (E dE w dW : FrP) :
    val (compRowF E dE w dW) = compRow (valP E) (valP dE) (valP w) (valP dW) := by
  unfold compRowF compRow; rw [val_add, val_pdetF, val_pdetF]

theorem val_rowValF (fc : Nat → Tri3) (U : Nat → Nat → FrP) (U' : Nat → Nat → Point Rat)
    (hU : ∀ h k, valP (U h k) = U' h k) (a b i j afb k sg : Nat) :
    val (rowValF fc U a b i j afb k sg) = rowVal fc U' a b i j afb k sg := by
  unfold rowValF rowVal
  dsimp only
  have hr := val_compRowF (subP (cptF fc (if afb = 0 then a else b) ((k+1)%3)) (cptF fc (if afb = 0 then a else b) k))
      (subP (U (if afb = 0 then a else b) ((k+1)%3)) (U (if afb = 0 then a else b) k))
      (subP (cptF fc b j) (cptF fc a i)) (subP (U b j) (U a i))
  rw [valP_subP, valP_subP, valP_subP, valP_subP, valP_cptF, valP_cptF, valP_cptF, valP_cptF,
    hU, hU, hU, hU] at hr
  split
  · rw [hr, Rat.one_mul]
  · rw [val_neg, hr, Rat.neg_mul, Rat.one_mul]

theorem val_rowCF (fc : Nat → Tri3) (U : Nat → Nat → FrP) (U' : Nat → Nat → Point Rat)
    (hU : ∀ h k, valP (U h k) = U' h k) (c : Nat) : val (rowCF fc U c) = rowC fc U' c :=
  val_rowValF fc U U' hU _ _ _ _ _ _ _

theorem slotTestF_eq (σ : Nat) (v lo : Fr) : slotTestF σ v lo = slotTest σ (val v) (val lo) := by
  unfold slotTestF slotTest
  split
  · rw [eqb_eq, val_zero]
  · rw [leb_eq]

theorem val_etaLoF (e : EtaRec) (σ : Nat) : val (etaLoF e σ) = etaLo e σ := by
  unfold val etaLoF etaLo toI I.val
  dsimp only
  rw [show (((etaM e σ).toNat : Nat) : Int) - (((-etaM e σ).toNat : Nat) : Int) = etaM e σ by omega,
    Nat.sub_eq, Nat.pow_eq, Nat.sub_add_cancel (Nat.two_pow_pos _), Rat.mkRat_eq_div, Rat.natCast_pow]
  rfl

theorem boundedRowTest_eq_F (fc : Nat → Tri3) (U : Nat → Nat → FrP) (U' : Nat → Nat → Point Rat)
    (hU : ∀ h k, valP (U h k) = U' h k) (n slot c : Nat) (lo : Fr) :
    boundedRowTest fc U' n slot c (val lo) = boundedRowTestF fc U n slot c lo := by
  unfold boundedRowTest boundedRowTestF
  rw [slotTestF_eq, val_rowCF fc U U' hU]

/-- A block of eta-row tests in fraction form. -/
theorem etaBlock_eq (fc : Nat → Tri3) (U : Nat → Nat → FrP) (U' : Nat → Nat → Point Rat)
    (hU : ∀ h k, valP (U h k) = U' h k) (n σ : Nat) (l : List Nat) :
    l.all (fun i => boundedRowTest fc U' n σ (etaRec i).1 (etaLo (etaRec i) σ)) =
      l.all (fun i => boundedRowTestF fc U n σ (etaRecF i).1 (etaLoF (etaRecF i) σ)) := by
  rw [etaRecF_eq]
  congr 1
  funext i
  rw [← val_etaLoF, boundedRowTest_eq_F fc U U' hU]

/-- A block of eta-row tests from its fraction form. -/
theorem etaBlock_of_F (fc : Nat → Tri3) (U : Nat → Nat → FrP) (U' : Nat → Nat → Point Rat)
    (hU : ∀ h k, valP (U h k) = U' h k) (n σ : Nat) (l : List Nat)
    (h : l.all (fun i => boundedRowTestF fc U n σ (etaRecF i).1 (etaLoF (etaRecF i) σ)) = true) :
    l.all (fun i => boundedRowTest fc U' n σ (etaRec i).1 (etaLo (etaRec i) σ)) = true := by
  rw [etaBlock_eq fc U U' hU]; exact h

/-- A block of slot 10 eta-row tests (bound divided by `csC`) from its fraction form. -/
theorem etaBlock10_of_F (fc : Nat → Tri3) (U : Nat → Nat → FrP) (U' : Nat → Nat → Point Rat)
    (hU : ∀ h k, valP (U h k) = U' h k) (n : Nat) (l : List Nat)
    (h : l.all (fun i => boundedRowTestF fc U n 10 (etaRecF i).1
      (div (etaLoF (etaRecF i) 10) (ofRat csC))) = true) :
    l.all (fun i => boundedRowTest fc U' n 10 (etaRec i).1 (heightSlotLower (etaLo (etaRec i)) 10)) = true := by
  rw [← etaRecF_eq]
  have e : ∀ i, heightSlotLower (etaLo (etaRecF i)) 10 = val (div (etaLoF (etaRecF i) 10) (ofRat csC)) := by
    intro i; rw [val_div, val_etaLoF, val_ofRat]; rfl
  simp only [e, boundedRowTest_eq_F fc U U' hU]
  exact h

end

end ConvexUnfolding.SectionJ.Canonical.Frac
