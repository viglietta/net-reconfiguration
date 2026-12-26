module

public import ConvexUnfolding.Nets.Canonical.X1FracCheck

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Nominal contact margin checks in natural-number fractions

`contactMarginCheckF` is `contactMarginCheck` with every rational written as a natural-number
fraction: the row coefficients from the fraction table `VF` and the recorded points `pointF`, and
the certificate `rowCertOK` with the same constants as fractions (`rowCertOKF`). Comparisons are
cross multiplications. `nominalContactCheckF2_eq` proves the resulting check equal to
`nominalContactCheck`.
-/

@[expose] public noncomputable section

namespace ConvexUnfolding.SectionJ.Canonical.X1F

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionC.DyadicBounds (power)
open ConvexUnfolding.SectionJ.Canonical.Frac (Fr FrP)

/-! ### Minimum, constants -/

def minF (x y : Fr) : Fr := if Frac.leb x y then x else y

theorem val_minF (x y : Fr) : Frac.val (minF x y) = min (Frac.val x) (Frac.val y) := by
  unfold minF
  rw [Rat.min_def, Frac.leb_eq]
  by_cases h : Frac.val x ≤ Frac.val y <;> simp [h]

def powF (k : Nat) : Fr := (2^k, 0, 0)

theorem val_powF (k : Nat) : Frac.val (powF k) = power k := val_pow2 k

def nuW : Fr := Frac.div oneF (powF 600)

theorem val_nuW : Frac.val nuW = ReliefSelection.nu := by
  unfold nuW ReliefSelection.nu; rw [Frac.val_div, val_one, val_powF]

theorem val_bfR (i : Nat) : Frac.val (bfR i) = ReliefSelection.baselineFactor i := by
  rw [Frac.val_eq_ratQ]
  match i with
  | 0 => rfl
  | 1 => rfl
  | _+2 => rfl

theorem val_blR (i : Nat) : Frac.val (blR i) = ReliefSelection.baselineLambda i := by
  rw [Frac.val_eq_ratQ]
  match i with
  | 0 => rfl
  | _+1 => rfl

def r256F : Fr := (256, 0, 999999)
def r64F : Fr := (64, 0, 0)

theorem val_r256 : Frac.val r256F = 256/1000000 := by rw [Frac.val_eq_ratQ]; rfl
theorem val_r64 : Frac.val r64F = 64 := by rw [Frac.val_eq_ratQ]; rfl

/-! ### Row polynomials -/

/-- `(c, q0, q1, q2, q3, kw)`. -/
abbrev RowF := Fr × Fr × Fr × Fr × Fr × Fr

def valR (R : RowF) : RowPoly :=
  ⟨Frac.val R.1, Frac.val R.2.1, Frac.val R.2.2.1, Frac.val R.2.2.2.1, Frac.val R.2.2.2.2.1,
    Frac.val R.2.2.2.2.2⟩

def bCoefF (q : Fr) (i : Nat) : Fr := Frac.div (Frac.mul (Frac.mul q (powF 700)) (bfR i)) (blR i)

theorem val_bCoefF (q : Fr) (i : Nat) : Frac.val (bCoefF q i) = bCoef (Frac.val q) i := by
  unfold bCoefF bCoef
  rw [Frac.val_div, Frac.val_mul, Frac.val_mul, val_powF, val_bfR, val_blR]

def KF (R : RowF) : Fr :=
  Frac.add (Frac.add R.1 (Frac.mul nuW (Frac.add (bCoefF R.2.1 0) (Frac.mul twoF (bCoefF R.2.2.1 1)))))
    (Frac.mul (Frac.mul threeF nuW) R.2.2.2.2.2)

theorem val_KF (R : RowF) : Frac.val (KF R) = (valR R).K := by
  unfold KF RowPoly.K RowPoly.b0 RowPoly.b1
  simp only [Frac.val_add, Frac.val_mul, val_bCoefF, val_nuW, val_two, val_three, valR]

def loBF (b : Fr) : Fr := minF b (Frac.mul b (Frac.sub oneF (Frac.div oneF (powF 60))))

theorem val_loBF (b : Fr) : Frac.val (loBF b) = loB (Frac.val b) := by
  unfold loBF loB
  rw [val_minF, Frac.val_mul, Frac.val_sub, Frac.val_div, val_one, val_powF]

def mLoF (R : RowF) : Fr :=
  let etaM := Frac.div nuW r64F
  Frac.add (Frac.add (Frac.div (KF R) etaM)
      (Frac.add (Frac.add (Frac.add (loBF (bCoefF R.2.1 0)) (loBF (bCoefF R.2.2.1 1)))
        (loBF (bCoefF R.2.2.2.1 2))) (minF Frac.zero (Frac.neg (Frac.mul R.2.2.2.2.2 r256F)))))
    (Frac.mul (minF Frac.zero (Frac.mul R.2.2.2.2.1 (powF 1212))) etaM)

theorem val_mLoF (R : RowF) : Frac.val (mLoF R) = (valR R).mLo := by
  unfold mLoF RowPoly.mLo RowPoly.bLo RowPoly.Cq RowPoly.b0 RowPoly.b1 RowPoly.b2 etaMax
  simp only [Frac.val_add, Frac.val_mul, Frac.val_div, Frac.val_neg, val_KF, val_loBF, val_minF,
    val_bCoefF, val_nuW, val_r64, val_r256, val_powF, Frac.val_zero, valR]

def rowCertOKF (R : RowF) : Bool :=
  (Frac.leb Frac.zero (KF R) && Frac.leb (Frac.div oneF (powF 1391)) (mLoF R)) ||
  (Frac.eqb R.1 Frac.zero && Frac.eqb R.2.1 Frac.zero && Frac.eqb R.2.2.1 Frac.zero &&
    Frac.eqb R.2.2.2.1 Frac.zero && Frac.eqb R.2.2.2.2.2 Frac.zero &&
    Frac.leb (Frac.div oneF (powF 1997)) R.2.2.2.2.1)

theorem rowCertOKF_eq (R : RowF) : rowCertOKF R = rowCertOK (valR R) := by
  unfold rowCertOKF rowCertOK muC
  simp only [Frac.leb_eq, Frac.eqb_eq, Frac.val_zero, val_KF, val_mLoF, Frac.val_div, val_one,
    val_powF]
  rfl

def signedPolyF (C : Nat → Fr) (pos : Bool) : RowF :=
  let sg := if pos then oneF else negOneF
  (Frac.mul sg (C 0), Frac.mul sg (C 5), Frac.mul sg (C 6), Frac.mul sg (C 7), Frac.mul sg (C 8),
    Frac.zero)

theorem valR_signedPolyF (C : Nat → Fr) (C' : Nat → Rat) (h : ∀ s, Frac.val (C s) = C' s)
    (pos : Bool) : valR (signedPolyF C pos) = Canonical.signedPoly C' pos := by
  have hs : Frac.val (if pos then oneF else negOneF) = Canonical.rowSign pos := by
    unfold Canonical.rowSign; cases pos <;> simp [val_one, val_negOne]
  unfold signedPolyF Canonical.signedPoly valR
  simp only [Frac.val_mul, hs, h, Frac.val_zero]

def rowMarginCheckF (C : Nat → Fr) (pos : Bool) : Bool :=
  (List.range 4).all (fun j => Frac.eqb (C (j+1)) Frac.zero) && rowCertOKF (signedPolyF C pos)

theorem rowMarginCheckF_eq (C : Nat → Fr) (C' : Nat → Rat) (h : ∀ s, Frac.val (C s) = C' s)
    (pos : Bool) : rowMarginCheckF C pos = Canonical.rowMarginCheck C' pos := by
  unfold rowMarginCheckF Canonical.rowMarginCheck
  rw [rowCertOKF_eq, valR_signedPolyF C C' h]
  simp only [Frac.eqb_eq, h, Frac.val_zero]

def checkedSignF (C : Nat → Fr) : Option Bool :=
  if rowMarginCheckF C true then some true
  else if rowMarginCheckF C false then some false else none

theorem checkedSignF_eq (C : Nat → Fr) (C' : Nat → Rat) (h : ∀ s, Frac.val (C s) = C' s) :
    checkedSignF C = Canonical.checkedSign C' := by
  unfold checkedSignF Canonical.checkedSign
  rw [rowMarginCheckF_eq C C' h, rowMarginCheckF_eq C C' h]

/-! ### Contact rows -/

def axisF (c : Canonical.ContactCode) (a : Canonical.RowCode) : FrP :=
  let q := if a.2.2.1=0 then c.2.1 else c.1
  let k := a.2.2.2.1
  scale2F (if a.2.2.2.2 then oneF else negOneF) (sub2F (pointF q ((k+1)%3)) (pointF q k))

theorem vq_axisF (c : Canonical.ContactCode) (a : Canonical.RowCode) :
    vq (axisF c a) = (Canonical.contactRow c a).2.2 := by
  have hs : Frac.val (if a.2.2.2.2 then oneF else negOneF) = (if a.2.2.2.2 then 1 else -1) := by
    cases a.2.2.2.2 <;> simp [val_one, val_negOne]
  unfold axisF Canonical.contactRow CanB.rowOf
  rw [vq_scale2F, vq_sub2F, vq_pointF, vq_pointF, hs]
  by_cases h0 : a.2.2.1 = 0 <;> simp only [h0, ↓reduceIte] <;> rfl

def coefF (V : Nat → Nat → Nat → FrP) (c : Canonical.ContactCode) (a : Canonical.RowCode)
    (s : Nat) : Fr :=
  det2F (axisF c a) (sub2F (V s c.1 a.2.1) (V s c.2.1 a.1))

theorem val_coefF (c : Canonical.ContactCode) (a : Canonical.RowCode) (s : Nat) :
    Frac.val (coefF VF c a s) = Canonical.contactCoefficients Canonical.nominalSlots c a s := by
  unfold coefF Canonical.contactCoefficients Canonical.rowSlot
  rw [val_det2F, vq_axisF, vq_sub2F, vq_VF, vq_VF]
  rfl

def contactMarginCheckF (V : Nat → Nat → Nat → FrP) (c : Canonical.ContactCode) : Bool :=
  if c.2.2.1=0 then true else
    c.2.2.2.all (fun a => (checkedSignF (coefF V c a)).isSome) &&
    (if c.2.2.1=1 then
      c.2.2.2.any (fun a => checkedSignF (coefF V c a)==some true)
    else c.2.2.2.all (fun a => checkedSignF (coefF V c a)==some true))

def nominalContactCheckF2 (c : Canonical.ContactCode) : Bool := contactMarginCheckF VF c

theorem nominalContactCheckF2_eq : nominalContactCheckF2 = Canonical.nominalContactCheck := by
  funext c
  have h : ∀ a, checkedSignF (coefF VF c a) =
      Canonical.checkedSign (Canonical.contactCoefficients Canonical.nominalSlots c a) :=
    fun a => checkedSignF_eq _ _ (val_coefF c a)
  unfold nominalContactCheckF2 contactMarginCheckF Canonical.nominalContactCheck
    Canonical.contactMarginCheck
  simp only [h]

end ConvexUnfolding.SectionJ.Canonical.X1F
