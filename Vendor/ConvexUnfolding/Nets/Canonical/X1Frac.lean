module

public import ConvexUnfolding.Nets.Canonical.X1FracData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The nominal slots of the X1 contacts in natural-number fractions

Every function that `nominalSlots` evaluates (points, heights, face gradients, cap slots, the
footprint points and the source phases) is written again on natural-number fractions
(`Frac.Fr`, `(p, q, e)` for `(p - q)/(e+1)`), so that the kernel evaluates it with `Nat`
operations only. The inputs are the literal tables of `X1FracData`. `vq_nomSlotF` proves that
`nomSlotF s q k` stands for `nominalSlots s q k`.
-/

@[expose] public noncomputable section

namespace ConvexUnfolding.SectionJ.Canonical.X1F

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (vtab glob)
open ConvexUnfolding.SectionJ.Canonical.Frac (Fr FrP)

/-! ### Constants and plane operations -/

/-- The point a pair of fractions stands for. -/
def vq (p : FrP) : Q2 := (Frac.val p.1, Frac.val p.2)

/-- A fraction triple read as a value with a pair. -/
def v3 (x : Fr × FrP) : Rat × Q2 := (Frac.val x.1, vq x.2)

def oneF : Fr := (1,0,0)
def negOneF : Fr := (0,1,0)
def twoF : Fr := (2,0,0)
def threeF : Fr := (3,0,0)
def halfF : Fr := (1,0,1)

theorem val_nat (n : Nat) : Frac.val (n,0,0) = (n : Rat) := by
  show Frac.I.val ((n:Int) - ((0:Nat):Int), 0) = _
  rw [Frac.I.val_int, show ((n:Int) - ((0:Nat):Int)) = (n:Int) by omega]
  exact Rat.intCast_natCast n

theorem val_one : Frac.val oneF = 1 := by rw [Frac.val_eq_ratQ]; rfl
theorem val_negOne : Frac.val negOneF = -1 := by rw [Frac.val_eq_ratQ]; rfl
theorem val_two : Frac.val twoF = 2 := by rw [Frac.val_eq_ratQ]; rfl
theorem val_three : Frac.val threeF = 3 := by rw [Frac.val_eq_ratQ]; rfl
theorem val_half : Frac.val halfF = 1/2 := by rw [Frac.val_eq_ratQ]; rfl
theorem vq_zeroP : vq Frac.zeroP = (0,0) := Frac.valP_zeroP

def add2F (a b : FrP) : FrP := (Frac.add a.1 b.1, Frac.add a.2 b.2)
def sub2F (a b : FrP) : FrP := (Frac.sub a.1 b.1, Frac.sub a.2 b.2)
def scale2F (c : Fr) (a : FrP) : FrP := (Frac.mul c a.1, Frac.mul c a.2)
def dot2F (a b : FrP) : Fr := Frac.add (Frac.mul a.1 b.1) (Frac.mul a.2 b.2)
def det2F (a b : FrP) : Fr := Frac.sub (Frac.mul a.1 b.2) (Frac.mul a.2 b.1)
def J2F (a : FrP) : FrP := (Frac.neg a.2, a.1)
def strainF (g p : FrP) : FrP := scale2F (Frac.div (dot2F g p) twoF) g

theorem vq_add2F (a b : FrP) : vq (add2F a b) = add2 (vq a) (vq b) := by
  simp only [vq, add2F, add2, Frac.val_add]
theorem vq_sub2F (a b : FrP) : vq (sub2F a b) = sub2 (vq a) (vq b) := by
  simp only [vq, sub2F, sub2, Frac.val_sub]
theorem vq_scale2F (c : Fr) (a : FrP) : vq (scale2F c a) = scale2 (Frac.val c) (vq a) := by
  simp only [vq, scale2F, scale2, Frac.val_mul]
theorem val_dot2F (a b : FrP) : Frac.val (dot2F a b) = dot2 (vq a) (vq b) := by
  simp only [vq, dot2F, dot2, Frac.val_add, Frac.val_mul]
theorem val_det2F (a b : FrP) : Frac.val (det2F a b) = det2 (vq a) (vq b) := by
  simp only [vq, det2F, det2, Frac.val_sub, Frac.val_mul]
theorem vq_J2F (a : FrP) : vq (J2F a) = J2 (vq a) := by
  simp only [vq, J2F, J2, Frac.val_neg]
theorem vq_strainF (g p : FrP) : vq (strainF g p) = strain (vq g) (vq p) := by
  simp only [strainF, strain, vq_scale2F, Frac.val_div, val_dot2F, val_two]

/-! ### Points, heights and face gradients -/

/-- Layout point `i`. -/
def ptF (i : Nat) : FrP := lk 64 ptsR Frac.zeroP i

theorem vq_ptF (i : Nat) : vq (ptF i) = lk 64 CanB.ptsC (0,0) i := by
  unfold ptF lk
  rw [ptsC_eq]
  exact Frac.getD2_ratP ptsR (i/64) (i%64)

/-- Corner `k` of the recorded triangle of face `q`. -/
def pointF (q k : Nat) : FrP := ((triList (lk 64 CanB.facesC (0,0,0) q)).map ptF).getD k Frac.zeroP

theorem vq_pointF (q k : Nat) : vq (pointF q k) = canonicalPoint q k := by
  unfold pointF canonicalPoint CanB.triL
  generalize triList (lk 64 CanB.facesC (0,0,0) q) = l
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
  cases l[k]? with
  | none => exact vq_zeroP
  | some i => exact vq_ptF i

def spF (a : SP) : Fr := (a.p, a.n, 0)

theorem val_spF (a : SP) : Frac.val (spF a) = (a.val : Rat) := by
  show Frac.I.val ((a.p:Int) - (a.n:Int), 0) = _
  rw [Frac.I.val_int]
  rfl

def hcF (v : Nat) : Fr := Frac.div (spF (heightRecord (Con.RefSem.unshift 0 v)).h0) (glob.dh, 0, 0)

theorem val_hcF (v : Nat) : Frac.val (hcF v) = baseConstant 0 v := by
  unfold hcF baseConstant
  rw [Frac.val_div, val_spF, val_nat]

def hsF (j v : Nat) : Fr :=
  Frac.div (spF (heightCoeff (heightRecord (Con.RefSem.unshift 0 v)) j)) (glob.dh, 0, 0)

theorem val_hsF (j v : Nat) : Frac.val (hsF j v) = baseSlope 0 j v := by
  unfold hsF baseSlope
  rw [Frac.val_div, val_spF, val_nat]

def gradientF (P : Nat → FrP) (H : Nat → Fr) (f : Tri) : FrP :=
  let u := sub2F (P f.2.1) (P f.1)
  let v := sub2F (P f.2.2) (P f.1)
  let d := det2F u v
  let x := Frac.sub (H f.2.1) (H f.1)
  let y := Frac.sub (H f.2.2) (H f.1)
  (Frac.div (Frac.sub (Frac.mul x v.2) (Frac.mul y u.2)) d,
    Frac.div (Frac.sub (Frac.mul u.1 y) (Frac.mul v.1 x)) d)

theorem vq_gradientF (P : Nat → FrP) (P' : Nat → Q2) (H : Nat → Fr) (H' : Nat → Rat) (f : Tri)
    (hP : ∀ i, vq (P i) = P' i) (hH : ∀ i, Frac.val (H i) = H' i) :
    vq (gradientF P H f) = gradient P' H' f := by
  have h1 : ∀ i, Frac.val (P i).1 = (P' i).1 := fun i => by rw [← hP i]; rfl
  have h2 : ∀ i, Frac.val (P i).2 = (P' i).2 := fun i => by rw [← hP i]; rfl
  simp only [vq, gradientF, gradient, sub2F, det2F, sub2, det2, Frac.val_div, Frac.val_sub,
    Frac.val_mul, h1, h2, hH]

def cgradF (H : Nat → Fr) (q : Nat) : FrP :=
  gradientF (pointF q) (fun k => H (corner (lk 64 CF (0,0,0) q) k)) (0,1,2)

theorem vq_cgradF (H : Nat → Fr) (H' : Nat → Rat) (hH : ∀ v, Frac.val (H v) = H' v) (q : Nat) :
    vq (cgradF H q) = canonicalGradient H' q := by
  unfold cgradF canonicalGradient
  exact vq_gradientF _ _ _ _ _ (fun i => vq_pointF q i) (fun i => hH _)

theorem vq_cgrad0 (q : Nat) : vq (cgradF hcF q) = canonicalGradient (baseConstant 0) q :=
  vq_cgradF _ _ val_hcF q

theorem vq_cgradS (j q : Nat) : vq (cgradF (hsF j) q) = canonicalGradient (baseSlope 0 j) q :=
  vq_cgradF _ _ (val_hsF j) q

/-! ### Cap slots and slot values -/

def capSlotF (s q : Nat) (p : FrP) : FrP :=
  if s=0 then strainF (cgradF hcF q) p
  else if s≤4 then
    let g0 := cgradF hcF q
    let g1 := cgradF (hsF (s-1)) q
    scale2F halfF (add2F (scale2F (dot2F g0 p) g1) (scale2F (dot2F g1 p) g0))
  else strainF (cgradF (hsF (s-5)) q) p

theorem vq_capSlotF (s q : Nat) (p : FrP) : vq (capSlotF s q p) = canonicalCapSlot s q (vq p) := by
  unfold capSlotF canonicalCapSlot
  by_cases h0 : s = 0
  · simp only [h0, ↓reduceIte, vq_strainF, vq_cgrad0]
  · by_cases h4 : s ≤ 4
    · simp only [h0, h4, ↓reduceIte, vq_scale2F, vq_add2F, val_dot2F, vq_cgrad0, vq_cgradS, val_half]
    · simp only [h0, h4, ↓reduceIte, vq_strainF, vq_cgradS]

def slotValueF (s q : Nat) (ff : Fr × FrP) (p : FrP) : FrP :=
  add2F (capSlotF s q p) (add2F ff.2 (scale2F ff.1 (J2F p)))

theorem vq_slotValueF (s q : Nat) (ff : Fr × FrP) (p : FrP) :
    vq (slotValueF s q ff p) = canonicalSlotValue s q (v3 ff) (vq p) := by
  simp only [slotValueF, canonicalSlotValue, vq_add2F, vq_capSlotF, vq_scale2F, vq_J2F, v3]

/-! ### Footprint points and source phases -/

def footF (v : Nat) : FrP :=
  match vtab[CanB.un1 v]? with
  | some r => (Frac.mul (spF r.x) (Frac.div oneF (glob.dx, 0, 0)),
      Frac.mul (spF r.y) (Frac.div oneF (glob.dx, 0, 0)))
  | none => Frac.zeroP

theorem vq_footF (v : Nat) : vq (footF v) = CanB.footP v := by
  unfold footF CanB.footP Con.RefSem.footTable
  cases vtab[CanB.un1 v]? with
  | none => exact vq_zeroP
  | some r => simp only [vq, Frac.val_mul, Frac.val_div, val_spF, val_one, val_nat]

def tri3F (t : Fr × Fr × Fr) (i : Nat) : Fr := if i=0 then t.1 else if i=1 then t.2.1 else t.2.2

def w3 (t : Fr × Fr × Fr) : Rat × Rat × Rat := (Frac.val t.1, Frac.val t.2.1, Frac.val t.2.2)

theorem val_tri3F (t : Fr × Fr × Fr) (i : Nat) : Frac.val (tri3F t i) = tri3 (w3 t) i := by
  unfold tri3F tri3 w3
  split
  · rfl
  · split <;> rfl

def baryF (P : Nat → FrP) (z : FrP) : Fr × Fr × Fr :=
  let a := P 0
  let b := P 1
  let c := P 2
  let d := det2F (sub2F b a) (sub2F c a)
  (Frac.div (det2F (sub2F b z) (sub2F c z)) d, Frac.div (det2F (sub2F c z) (sub2F a z)) d,
    Frac.div (det2F (sub2F a z) (sub2F b z)) d)

theorem w3_baryF (P : Nat → FrP) (P' : Nat → Q2) (hP : ∀ i, vq (P i) = P' i) (z : FrP) :
    w3 (baryF P z) = bary P' (vq z) := by
  simp only [w3, baryF, bary, Frac.val_div, val_det2F, vq_sub2F, hP]

def sourcePhasesF (P : Nat → FrP) (s0 st m0x m0y mtx mty : Fr) : List (Fr × FrP) :=
  let lam0 := baryF P Frac.zeroP
  let lx := baryF P (oneF, Frac.zero)
  let ly := baryF P (Frac.zero, oneF)
  let ell := fun i => Frac.add (Frac.add (Frac.mul (tri3F lam0 i) st)
    (Frac.mul (Frac.sub (tri3F lx i) (tri3F lam0 i)) mtx))
    (Frac.mul (Frac.sub (tri3F ly i) (tri3F lam0 i)) mty)
  [(Frac.sub s0 (ell 0), scale2F negOneF (J2F (sub2F (m0x, m0y) (scale2F (ell 0) (P 0))))),
   (ell 2, scale2F (Frac.neg (ell 2)) (J2F (P 2))),
   (Frac.zero, Frac.zeroP)]

theorem sourcePhasesF_map (P : Nat → FrP) (P' : Nat → Q2) (hP : ∀ i, vq (P i) = P' i)
    (s0 st m0x m0y mtx mty : Fr) :
    (sourcePhasesF P s0 st m0x m0y mtx mty).map v3 =
      sourcePhases P' (Frac.val s0) (Frac.val st) (Frac.val m0x) (Frac.val m0y) (Frac.val mtx)
        (Frac.val mty) := by
  have hz : vq Frac.zeroP = ((0 : Rat), (0 : Rat)) := vq_zeroP
  have hx : vq (oneF, Frac.zero) = ((1 : Rat), (0 : Rat)) := by
    simp only [vq, val_one, Frac.val_zero]
  have hy : vq (Frac.zero, oneF) = ((0 : Rat), (1 : Rat)) := by
    simp only [vq, val_one, Frac.val_zero]
  have hb0 := w3_baryF P P' hP Frac.zeroP
  have hbx := w3_baryF P P' hP (oneF, Frac.zero)
  have hby := w3_baryF P P' hP (Frac.zero, oneF)
  rw [hz] at hb0
  rw [hx] at hbx
  rw [hy] at hby
  simp only [sourcePhasesF, sourcePhases, List.map_cons, List.map_nil, v3, Frac.val_sub,
    Frac.val_add, Frac.val_mul, val_tri3F, hb0, hbx, hby, vq_scale2F, vq_J2F, vq_sub2F, val_negOne,
    Frac.val_neg, hP, Frac.val_zero, vq_zeroP]
  rfl

set_option exponentiation.threshold 2000 in
def nuF : Fr := Frac.div oneF (2^600, 0, 0)
set_option exponentiation.threshold 2000 in
def deltaF : Fr := Frac.div oneF (2^120, 0, 0)
def circF : FrP :=
  (halfF, Frac.div (Frac.mul deltaF (Frac.add oneF deltaF)) (Frac.add oneF (Frac.mul twoF deltaF)))

theorem val_pow2 (k : Nat) : Frac.val (2^k, 0, 0) = (2 : Rat)^k := by
  rw [val_nat, Rat.natCast_pow]
  rfl

theorem val_nuF : Frac.val nuF = nuC := by
  unfold nuF nuC
  rw [Frac.val_div, val_one, val_pow2]

theorem val_deltaF : Frac.val deltaF = deltaC := by
  unfold deltaF deltaC
  rw [Frac.val_div, val_one, val_pow2]

theorem vq_circF : vq circF = circumC := by
  simp only [vq, circF, circumC, val_half, Frac.val_div, Frac.val_mul, Frac.val_add, val_one,
    val_two, val_deltaF]

def phaseF (c : Nat) : Fr × FrP :=
  (sourcePhasesF footF nuF (Frac.mul threeF nuF) (Frac.mul nuF circF.1) (Frac.mul nuF circF.2)
    (Frac.mul (Frac.mul threeF nuF) circF.1) (Frac.mul (Frac.mul threeF nuF) circF.2)).getD c
    (Frac.zero, Frac.zeroP)

theorem v3_phaseF (c : Nat) : v3 (phaseF c) = canonicalPhase nuC circumC c := by
  unfold phaseF canonicalPhase
  have hm := sourcePhasesF_map footF CanB.footP vq_footF nuF (Frac.mul threeF nuF)
    (Frac.mul nuF circF.1) (Frac.mul nuF circF.2) (Frac.mul (Frac.mul threeF nuF) circF.1)
    (Frac.mul (Frac.mul threeF nuF) circF.2)
  have h1 : Frac.val circF.1 = circumC.1 := by rw [← vq_circF]; rfl
  have h2 : Frac.val circF.2 = circumC.2 := by rw [← vq_circF]; rfl
  simp only [Frac.val_mul, val_three, val_nuF, h1, h2] at hm
  rw [← hm, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (sourcePhasesF _ _ _ _ _ _ _)[c]? with
  | none => simp only [Option.map_none, Option.getD_none, v3, Frac.val_zero, vq_zeroP]
  | some x => rfl

/-! ### Candidate field values -/

theorem ffT_get (i : Nat) (x : Fr × FrP) (h : FastTable.get none ffT i = some x) :
    v3 x = Registered.CanonicalData.candidateField (i%9) (i/9) := by
  have hm : i ∈ ffKeys := by
    rw [← ffT_keys]
    exact Classical.byContradiction (fun hn => by
      rw [FastTable.get_of_not_mem none ffT i hn] at h; cases h)
  have he := List.map_inj_left.mp ffT_ok i hm
  rw [h] at he
  simp only [Option.map_some, Option.some.injEq] at he
  rw [← he]
  unfold v3 ratF3 vq
  rw [Frac.val_eq_ratQ, Frac.val_eq_ratQ, Frac.val_eq_ratQ]
  rfl

def ffF (s q : Nat) : Fr × FrP :=
  if s < 9 then
    match FastTable.get none ffT (9*q+s) with
    | some x => x
    | none => (Frac.ofRat (Registered.CanonicalData.candidateField s q).1,
        Frac.ofRatP (Registered.CanonicalData.candidateField s q).2)
  else (Frac.ofRat (Registered.CanonicalData.candidateField s q).1,
    Frac.ofRatP (Registered.CanonicalData.candidateField s q).2)

theorem v3_ofRat (x : Rat × Q2) : v3 (Frac.ofRat x.1, Frac.ofRatP x.2) = x := by
  unfold v3 vq
  rw [Frac.val_ofRat]
  have := Frac.valP_ofRatP x.2
  unfold Frac.valP at this
  rw [this]

theorem v3_ffF (s q : Nat) : v3 (ffF s q) = Registered.CanonicalData.candidateField s q := by
  unfold ffF
  split
  · rename_i hs
    split
    · rename_i x hx
      rw [ffT_get _ x hx]
      have h1 : (9*q+s)%9 = s := by omega
      have h2 : (9*q+s)/9 = q := by omega
      rw [h1, h2]
    · exact v3_ofRat _
  · exact v3_ofRat _

/-! ### The nominal slot -/

def nomSlotF (s q k : Nat) : FrP :=
  let c := canonicalComponent q
  let p := pointF q k
  let raw := sub2F (slotValueF s q (ffF s q) p) (capSlotF s (canonicalRoot c) (footF c))
  if s=0 then add2F raw (add2F (phaseF c).2 (scale2F (phaseF c).1 (J2F p))) else raw

theorem vq_nomSlotF (s q k : Nat) : vq (nomSlotF s q k) = nominalSlots s q k := by
  unfold nomSlotF nominalSlots canonicalNominalSlot
  have hp1 : vq (phaseF (canonicalComponent q)).2 = (canonicalPhase nuC circumC (canonicalComponent q)).2 := by
    rw [← v3_phaseF]; rfl
  have hp0 : Frac.val (phaseF (canonicalComponent q)).1 = (canonicalPhase nuC circumC (canonicalComponent q)).1 := by
    rw [← v3_phaseF]; rfl
  by_cases h0 : s = 0
  · simp only [h0, ↓reduceIte, vq_add2F, vq_sub2F, vq_slotValueF, vq_capSlotF, v3_ffF, vq_pointF,
      vq_footF, vq_scale2F, vq_J2F, hp1, hp0]
  · simp only [h0, ↓reduceIte, vq_sub2F, vq_slotValueF, vq_capSlotF, v3_ffF, vq_pointF, vq_footF]

end ConvexUnfolding.SectionJ.Canonical.X1F
