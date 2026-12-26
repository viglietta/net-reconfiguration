module

public import ConvexUnfolding.Nets.Canonical.WFrac
public import ConvexUnfolding.Nets.Canonical.WHeightT

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The W recurrence step check in unnormalized fractions

`stepWitnessF` is `stepWitness fc (zS fc σ)` with every rational computed as an unnormalized
fraction (`Frac.Fr`) and the field table read through a fraction-valued table `UF`.
`stepWitness_eq_F` proves the two Boolean functions equal whenever `UF` stands for the
rational table.
-/

@[expose] public section

namespace ConvexUnfolding.SectionJ.Canonical.Frac

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionJ.Canonical

noncomputable section

/-! ## Plane helpers -/

def pdotF (u v : FrP) : Fr := add (mul u.1 v.1) (mul u.2 v.2)
def psqF (u : FrP) : Fr := pdotF u u
def pdetF (u v : FrP) : Fr := sub (mul u.1 v.2) (mul u.2 v.1)
def crossQF (u v : FrP) (a b : Fr) : Fr :=
  add (mul (sub (mul a v.1) (mul b u.1)) (sub (mul a v.1) (mul b u.1)))
    (mul (sub (mul a v.2) (mul b u.2)) (sub (mul a v.2) (mul b u.2)))
def footRatioF (u v : FrP) (D : Fr) : FrP := (div (pdotF u v) (psqF u), div D (psqF u))
def two : Fr := (2, 0, 0)
def firstRatioF (u v : FrP) (a b D : Fr) : FrP :=
  (div (sub (mul (mul a b) (psqF u)) (mul (pdotF u v) (mul a a))) (mul (psqF u) (psqF u)),
   div (sub (mul (div (crossQF u v a b) (mul two D)) (psqF u)) (mul D (mul a a))) (mul (psqF u) (psqF u)))
def firstPolarF (u v : FrP) (a0 b0 a1 b1 D : Fr) : FrP :=
  subP (subP (firstRatioF u v (add a0 a1) (add b0 b1) D) (firstRatioF u v a0 b0 D)) (firstRatioF u v a1 b1 D)

theorem val_pdotF (u v : FrP) : val (pdotF u v) = pdot (valP u) (valP v) := by
  unfold pdotF pdot valP; rw [val_add, val_mul, val_mul]

theorem val_psqF (u : FrP) : val (psqF u) = psq (valP u) := val_pdotF u u

theorem val_pdetF (u v : FrP) : val (pdetF u v) = pdet (valP u) (valP v) := by
  unfold pdetF pdet valP; rw [val_sub, val_mul, val_mul]

theorem val_crossQF (u v : FrP) (a b : Fr) :
    val (crossQF u v a b) = crossQ (valP u) (valP v) (val a) (val b) := by
  unfold crossQF crossQ valP
  simp only [val_add, val_sub, val_mul]

theorem val_two : val two = 2 := by
  have : two = ofInt 2 := rfl
  rw [this, val_int]; rfl

theorem valP_footRatioF (u v : FrP) (D : Fr) :
    valP (footRatioF u v D) = footRatio (valP u) (valP v) (val D) := by
  unfold footRatioF footRatio
  show (val _, val _) = _
  rw [val_div, val_div, val_pdotF, val_psqF]

theorem valP_firstRatioF (u v : FrP) (a b D : Fr) :
    valP (firstRatioF u v a b D) = firstRatio (valP u) (valP v) (val a) (val b) (val D) := by
  unfold firstRatioF firstRatio
  show (val _, val _) = _
  simp only [val_div, val_sub, val_mul, val_pdotF, val_psqF, val_crossQF, val_two]

theorem valP_firstPolarF (u v : FrP) (a0 b0 a1 b1 D : Fr) :
    valP (firstPolarF u v a0 b0 a1 b1 D) =
      firstPolar (valP u) (valP v) (val a0) (val b0) (val a1) (val b1) (val D) := by
  unfold firstPolarF firstPolar
  rw [valP_subP, valP_subP, valP_firstRatioF, valP_firstRatioF, valP_firstRatioF, val_add, val_add]

/-! ## Steps -/

def ptF (i : Nat) : FrP := (ofInt (FlatSep.pt i).1, ofInt (FlatSep.pt i).2)
def cptF (fc : Nat → Tri3) (g k : Nat) : FrP := ptF (cornerId (fc g) k)
def uSF (fc : Nat → Tri3) (s : Step) : FrP := subP (cptF fc (sG s) (sKb s)) (cptF fc (sG s) (sKa s))
def vSF (fc : Nat → Tri3) (s : Step) : FrP := subP (cptF fc (sG s) (sKc s)) (cptF fc (sG s) (sKa s))
def zS0F (fc : Nat → Tri3) (s : Step) : FrP := footRatioF (uSF fc s) (vSF fc s) (pdetF (uSF fc s) (vSF fc s))
def incAF (fc : Nat → Tri3) (H : Nat → Fr) (s : Step) : Fr := sub (H (cid fc (sG s) (sKb s))) (H (cid fc (sG s) (sKa s)))
def incBF (fc : Nat → Tri3) (H : Nat → Fr) (s : Step) : Fr := sub (H (cid fc (sG s) (sKc s))) (H (cid fc (sG s) (sKa s)))
def zOfF (fc : Nat → Tri3) (H : Nat → Fr) (s : Step) : FrP :=
  firstRatioF (uSF fc s) (vSF fc s) (incAF fc H s) (incBF fc H s) (pdetF (uSF fc s) (vSF fc s))
def labF (i : Nat) : Nat := FastTable.lk2 0 labTT i
/-- `zz n` as a natural-number fraction with denominator `d+1`. -/
def zzF (n d : Nat) : Fr := (Nat.mul (Nat.sub 1 (Nat.mod n 2)) (Nat.div n 2), Nat.mul (Nat.mod n 2) (Nat.add (Nat.div n 2) 1), d)
def dhC1 : Nat := dhC - 1
def hCF (i : Nat) : Fr := zzF (FastTable.lk2 0 hgtTT (3*labF i)) dhC1
def hPF (i : Nat) : Nat := FastTable.lk2 0 hgtTT (3*labF i+1)
def hDF (i : Nat) : Fr := zzF (FastTable.lk2 0 hgtTT (3*labF i+2)) dhC1
def slopeF (p i : Nat) : Fr := if hPF i = p then hDF i else zero

def zSF (fc : Nat → Tri3) (σ : Nat) (s : Step) : FrP :=
  if σ = 0 then zOfF fc hCF s
  else if σ ≤ 5 then (if sPf s = σ-1 then
      firstPolarF (uSF fc s) (vSF fc s) (incAF fc hCF s) (incBF fc hCF s) (incAF fc (slopeF (σ-1)) s)
        (incBF fc (slopeF (σ-1)) s) (pdetF (uSF fc s) (vSF fc s)) else zeroP)
  else (if sPf s = σ-6 then zOfF fc (slopeF (σ-6)) s else zeroP)

def fstepF (z z1 u Ua Ub : FrP) : FrP := addP (addP Ua (cmulP z1 u)) (cmulP z (subP Ub Ua))

def newValsF (ka kb : Nat) (Ua Ub Uc : FrP) (k : Nat) : FrP :=
  if k = ka then Ua else if k = kb then Ub else Uc

def hingeAF (U : Nat → Nat → FrP) (s : Step) : FrP := if sG s = sF s then zeroP else U (sF s) (sFa s)
def hingeBF (U : Nat → Nat → FrP) (s : Step) : FrP := if sG s = sF s then zeroP else U (sF s) (sFb s)

def stepWitnessF (fc : Nat → Tri3) (σ : Nat) (U : Nat → Nat → FrP) (s : Step) : Bool :=
  (List.range 3).all fun k => eqbP (U (sG s) k)
    (newValsF (sKa s) (sKb s) (hingeAF U s) (hingeBF U s)
      (fstepF (zS0F fc s) (zSF fc σ s) (uSF fc s) (hingeAF U s) (hingeBF U s)) k)

theorem dhC_pos : 0 < dhC := by decide

theorem labF_eq (i : Nat) : labF i = labOf i := by
  unfold labF labOf; rw [labTT_eq, FastTable.lk2_ofChunks]; rfl

theorem hPF_eq (i : Nat) : hPF i = hP i := by
  unfold hPF hP; rw [labF_eq, hgtTT_eq, FastTable.lk2_ofChunks]; rfl

theorem val_zzF (n d : Nat) : val (zzF n d) = I.val (zz n, d) := by
  show I.val ((((1 - n % 2) * (n / 2) : Nat) : Int) - (((n % 2) * (n / 2 + 1) : Nat) : Int), d) = _
  unfold zz
  congr 2
  have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h2 with h2 | h2 <;> simp only [h2, ↓reduceIte] <;> push_cast <;> omega

theorem val_hCF (i : Nat) : val (hCF i) = hC i := by
  unfold hCF hC
  rw [val_zzF]
  unfold I.val dhC1
  rw [labF_eq, hgtTT_eq, FastTable.lk2_ofChunks, Nat.sub_add_cancel dhC_pos, Rat.mkRat_eq_div]; rfl

theorem val_hDF (i : Nat) : val (hDF i) = hD i := by
  unfold hDF hD
  rw [val_zzF]
  unfold I.val dhC1
  rw [labF_eq, hgtTT_eq, FastTable.lk2_ofChunks, Nat.sub_add_cancel dhC_pos, Rat.mkRat_eq_div]; rfl

theorem val_slopeF (p i : Nat) : val (slopeF p i) = slope p i := by
  unfold slopeF slope
  rw [hPF_eq]
  split
  · exact val_hDF i
  · exact val_zero

theorem valP_cptF (fc : Nat → Tri3) (g k : Nat) : valP (cptF fc g k) = cpt fc g k := by
  unfold cptF ptF cpt valP toQ
  rw [val_int, val_int]

theorem valP_uSF (fc : Nat → Tri3) (s : Step) : valP (uSF fc s) = uS fc s := by
  unfold uSF uS; rw [valP_subP, valP_cptF, valP_cptF]

theorem valP_vSF (fc : Nat → Tri3) (s : Step) : valP (vSF fc s) = vS fc s := by
  unfold vSF vS; rw [valP_subP, valP_cptF, valP_cptF]

theorem valP_zS0F (fc : Nat → Tri3) (s : Step) : valP (zS0F fc s) = zS0 fc s := by
  unfold zS0F zS0; rw [valP_footRatioF, val_pdetF, valP_uSF, valP_vSF]

theorem val_incAF (fc : Nat → Tri3) (H : Nat → Fr) (H' : Nat → Rat) (hH : ∀ i, val (H i) = H' i)
    (s : Step) : val (incAF fc H s) = incA fc H' s := by
  unfold incAF incA; rw [val_sub, hH, hH]

theorem val_incBF (fc : Nat → Tri3) (H : Nat → Fr) (H' : Nat → Rat) (hH : ∀ i, val (H i) = H' i)
    (s : Step) : val (incBF fc H s) = incB fc H' s := by
  unfold incBF incB; rw [val_sub, hH, hH]

theorem valP_zOfF (fc : Nat → Tri3) (H : Nat → Fr) (H' : Nat → Rat) (hH : ∀ i, val (H i) = H' i)
    (s : Step) : valP (zOfF fc H s) = zOf fc H' s := by
  unfold zOfF zOf
  rw [valP_firstRatioF, val_incAF fc H H' hH, val_incBF fc H H' hH, val_pdetF, valP_uSF, valP_vSF]

theorem valP_zSF (fc : Nat → Tri3) (σ : Nat) (s : Step) : valP (zSF fc σ s) = zS fc σ s := by
  unfold zSF zS
  by_cases h0 : σ = 0
  · simp only [h0, ↓reduceIte]; exact valP_zOfF fc hCF hC val_hCF s
  · simp only [h0, ↓reduceIte]
    by_cases h5 : σ ≤ 5
    · simp only [h5, ↓reduceIte]
      by_cases hp : sPf s = σ-1
      · simp only [hp, ↓reduceIte]
        rw [valP_firstPolarF, val_incAF fc hCF hC val_hCF, val_incBF fc hCF hC val_hCF,
          val_incAF fc _ _ (val_slopeF (σ-1)), val_incBF fc _ _ (val_slopeF (σ-1)), val_pdetF,
          valP_uSF, valP_vSF]
      · simp only [hp, ↓reduceIte]; exact valP_zeroP
    · simp only [h5, ↓reduceIte]
      by_cases hp : sPf s = σ-6
      · simp only [hp, ↓reduceIte]; exact valP_zOfF fc _ _ (val_slopeF (σ-6)) s
      · simp only [hp, ↓reduceIte]; exact valP_zeroP

theorem valP_fstepF (z z1 u Ua Ub : FrP) :
    valP (fstepF z z1 u Ua Ub) = fstep (valP z) (valP z1) (valP u) (valP Ua) (valP Ub) := by
  unfold fstepF fstep
  rw [valP_addP, valP_addP, valP_cmulP, valP_cmulP, valP_subP]

theorem valP_newValsF (ka kb : Nat) (Ua Ub Uc : FrP) (k : Nat) :
    valP (newValsF ka kb Ua Ub Uc k) = newVals ka kb (valP Ua) (valP Ub) (valP Uc) k := by
  unfold newValsF newVals
  split
  · rfl
  · split <;> rfl

theorem valP_hingeAF (U : Nat → Nat → FrP) (U' : Nat → Nat → Point Rat)
    (hU : ∀ h k, valP (U h k) = U' h k) (s : Step) : valP (hingeAF U s) = hingeA U' s := by
  unfold hingeAF hingeA
  split
  · exact valP_zeroP
  · exact hU _ _

theorem valP_hingeBF (U : Nat → Nat → FrP) (U' : Nat → Nat → Point Rat)
    (hU : ∀ h k, valP (U h k) = U' h k) (s : Step) : valP (hingeBF U s) = hingeB U' s := by
  unfold hingeBF hingeB
  split
  · exact valP_zeroP
  · exact hU _ _

/-- The fraction step check equals the rational one. -/
theorem stepWitness_eq_F (fc : Nat → Tri3) (σ : Nat) (U : Nat → Nat → FrP)
    (U' : Nat → Nat → Point Rat) (hU : ∀ h k, valP (U h k) = U' h k) :
    stepWitness fc (zS fc σ) U' = stepWitnessF fc σ U := by
  funext s
  unfold stepWitness stepWitnessF
  congr 1
  funext k
  rw [eqbP_eq]
  simp only [hU, valP_newValsF, valP_hingeAF U U' hU, valP_hingeBF U U' hU, valP_fstepF,
    valP_zS0F, valP_zSF, valP_uSF]

/-- `pfOK` from the indexed height tables, with the zero test on fractions. -/
def pfOKF (fc : Nat → Tri3) (s : Step) : Bool :=
  (List.range 3).all (fun k => eqb (hDF (cid fc (sG s) k)) zero || decide (hPF (cid fc (sG s) k) = sPf s))

theorem pfOKF_eq : pfOKF = pfOK := by
  funext fc s
  unfold pfOKF pfOK
  congr 1
  funext k
  rw [eqb_eq, val_hDF, val_zero, hPF_eq]

/-- `stepsOK` with `pfOKF`. -/
def stepsOKF (fc : Nat → Tri3) (ss : List Step) : Bool :=
  ss.all (fun s => pfOKF fc s && decide (sPf s < 5) && decide (sKa s < 3) && decide (sKb s < 3) &&
    decide (sKa s ≠ sKb s))

theorem stepsOKF_eq : stepsOKF = stepsOK := by
  funext fc ss
  unfold stepsOKF stepsOK
  rw [pfOKF_eq]

/-- A block of step checks from its fraction form. -/
theorem stepBlock_of_F (fc : Nat → Tri3) (σ : Nat) (U : Nat → Nat → FrP)
    (U' : Nat → Nat → Point Rat) (hU : ∀ h k, valP (U h k) = U' h k) (st : Nat → Step)
    (l : List Nat) (h : l.all (fun i => stepWitnessF fc σ U (st i)) = true) :
    l.all (fun i => stepWitness fc (zS fc σ) U' (st i)) = true := by
  rw [stepWitness_eq_F fc σ U U' hU]; exact h

end

end ConvexUnfolding.SectionJ.Canonical.Frac
