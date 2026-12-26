module

public import ConvexUnfolding.Nets.Tables.SlotPointsT
public import ConvexUnfolding.Nets.Tables.SlotValuesT0
public import ConvexUnfolding.Nets.Tables.SlotValuesT1
public import ConvexUnfolding.Nets.Tables.SlotValuesT2
public import ConvexUnfolding.Nets.Tables.SlotValuesT3
public import ConvexUnfolding.Nets.Tables.SlotValuesT4
public import ConvexUnfolding.Nets.Tables.SlotValuesT5
public import ConvexUnfolding.Nets.Tables.SlotValuesT6
public import ConvexUnfolding.Nets.Tables.SlotValuesT7
public import ConvexUnfolding.Nets.Tables.SlotValuesT8
public import ConvexUnfolding.Nets.Tables.SlotGradFast

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The canonical slot edge checks in natural-number fractions

`candidateSlotEdgeCheckN` is `candidateSlotEdgeCheck` computed without rational arithmetic: the
layout points, face gradients, heights and slot fields are natural-number fractions read from
literal trees, every operation is a `Frac` operation, and equal values are tested by cross
multiplication. `candidateSlotEdgeCheckN_eq` proves the two Boolean functions equal, and
`slotBlock_of_N` derives a block of the original checks from the fraction form.
-/

@[expose] public section

namespace ConvexUnfolding.SectionJ.Registered.SlotFrac

open ConvexUnfolding.SectionJ.Canonical.Frac
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionH.FixedSupport.Cert (glob)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.Registered.CanonicalData

noncomputable section

/-! ## Points -/

/-- Point `i` of the layout table. -/
def ptI (i : Nat) : FrP := FastTable.lk2 zeroP ptsCT i

theorem valP_ptI (i : Nat) : valP (ptI i) = lk 64 CanB.ptsC (0,0) i := by
  unfold ptI lk
  rw [ptsCT_eq, FastTable.lk2_ofChunks, ptsC_eq, getD2_ratP]

/-- `canonicalPoint q k` as a fraction point. -/
def ptN (q k : Nat) : FrP :=
  let t := FastTable.lk2 (0,0,0) facesCT q
  if k=0 then ptI t.1 else if k=1 then ptI t.2.1 else if k=2 then ptI t.2.2 else zeroP

theorem valP_ptN (q k : Nat) : valP (ptN q k) = canonicalPoint q k := by
  unfold ptN canonicalPoint CanB.triL
  rw [facesCT_eq, FastTable.lk2_ofChunks]
  unfold lk
  match k with
  | 0 => exact valP_ptI _
  | 1 => exact valP_ptI _
  | 2 => exact valP_ptI _
  | k+3 =>
    simp only [Nat.add_eq_zero_iff, show ¬(3 = 0) from by decide, and_false, ↓reduceIte,
      show k+3 ≠ 1 from by omega, show k+3 ≠ 2 from by omega]
    exact valP_zeroP

/-! ## Heights and gradients -/

def dhm1 : Nat := glob.dh - 1

theorem dh_pos : 0 < glob.dh := by decide

/-- A scaled height `a/dh` as a fraction. -/
def spF (a : SP) : Fr := (a.p, a.n, dhm1)

theorem val_spF (a : SP) : val (spF a) = (a.val : Rat)/(glob.dh : Rat) := by
  unfold val spF toI I.val dhm1 SP.val
  rw [Nat.sub_add_cancel dh_pos, Rat.mkRat_eq_div]

/-- `baseConstant 0` as a fraction. -/
def hcN (v : Nat) : Fr := spF (heightRecordF (SectionI.Con.RefSem.unshift 0 v)).h0
/-- `baseSlope 0 p` as a fraction. -/
def hsN (p v : Nat) : Fr := spF (heightCoeff (heightRecordF (SectionI.Con.RefSem.unshift 0 v)) p)

theorem val_hcN (v : Nat) : val (hcN v) = baseConstant 0 v := by
  unfold hcN; rw [val_spF, ← baseConstantF_eq]; rfl

theorem val_hsN (p v : Nat) : val (hsN p v) = baseSlope 0 p v := by
  unfold hsN; rw [val_spF, ← baseSlopeF_eq]; rfl

/-- `canonicalGradient` in fractions. -/
def gradN (H : Nat → Fr) (q : Nat) : FrP :=
  gradientF (ptN q) (fun k => H (corner (FastTable.lk2 (0,0,0) CFT q) k))

theorem valP_gradN (H : Nat → Fr) (H' : Nat → Rat) (hH : ∀ v, val (H v) = H' v) (q : Nat) :
    valP (gradN H q) = canonicalGradient H' q := by
  unfold gradN canonicalGradient
  rw [CFT_eq, FastTable.lk2_ofChunks]
  exact valP_gradientF _ _ _ _ (valP_ptN q) (fun k => hH _)

/-! ## The slot recurrence -/

def capN (s q : Nat) (p : FrP) : FrP :=
  if s=0 then strainF (gradN hcN q) p
  else if s≤4 then
    let g0 := gradN hcN q
    let g1 := gradN (hsN (s-1)) q
    scale2F halfF (add2F (scale2F (dot2F g0 p) g1) (scale2F (dot2F g1 p) g0))
  else strainF (gradN (hsN (s-5)) q) p

theorem valP_capN (s q : Nat) (p : FrP) : valP (capN s q p) = canonicalCapSlot s q (valP p) := by
  unfold capN canonicalCapSlot
  by_cases h0 : s = 0
  · simp only [h0, ↓reduceIte]
    rw [valP_strainF, valP_gradN _ _ val_hcN]
  · simp only [h0, ↓reduceIte]
    by_cases h4 : s ≤ 4
    · simp only [h4, ↓reduceIte]
      rw [valP_scale2F, val_halfF, valP_add2F, valP_scale2F, valP_scale2F, val_dot2F, val_dot2F,
        valP_gradN _ _ val_hcN, valP_gradN _ _ (val_hsN (s-1))]
    · simp only [h4, ↓reduceIte]
      rw [valP_strainF, valP_gradN _ _ (val_hsN (s-5))]

def valueN (s q : Nat) (ff : FrF) (p : FrP) : FrP :=
  add2F (capN s q p) (add2F ff.2 (scale2F ff.1 (J2F p)))

theorem valP_valueN (s q : Nat) (ff : FrF) (p : FrP) :
    valP (valueN s q ff p) = canonicalSlotValue s q (val3 ff) (valP p) := by
  unfold valueN canonicalSlotValue val3
  rw [valP_add2F, valP_add2F, valP_scale2F, valP_J2F, valP_capN]

def nextN (s f g ka kb : Nat) (ff : FrF) : FrF :=
  newFieldF (valueN s f ff) (capN s) (fun k => if k=0 then ptN f ka else ptN f kb) (g,0,1)

theorem val3_nextN (s f g ka kb : Nat) (ff : FrF) :
    val3 (nextN s f g ka kb ff) = canonicalSlotNext s f g ka kb (val3 ff) := by
  unfold nextN canonicalSlotNext
  apply val3_newFieldF
  · intro p; exact valP_valueN s f ff p
  · intro q p; exact valP_capN s q p
  · intro k
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; exact valP_ptN f ka
    · simp only [hk, ↓reduceIte]; exact valP_ptN f kb

def checkN (s f g fa fb ga gb : Nat) (ff fg : FrF) : Bool :=
  eqbP (ptN f fa) (ptN g ga) && eqbP (ptN f fb) (ptN g gb) &&
  eqb3 (nextN s f g fa fb ff) fg && eqb3 (nextN s g f ga gb fg) ff

theorem checkN_eq (s f g fa fb ga gb : Nat) (ff fg : FrF) :
    checkN s f g fa fb ga gb ff fg = canonicalSlotCheck s f g fa fb ga gb (val3 ff) (val3 fg) := by
  unfold checkN canonicalSlotCheck
  rw [eqbP_eq, eqbP_eq, eqb3_eq, eqb3_eq, val3_nextN, val3_nextN, valP_ptN, valP_ptN, valP_ptN,
    valP_ptN]

/-! ## Fields and edges -/

def fieldN (s q : Nat) : FrF :=
  if s=0 then slotField0N q else
  if s=1 then slotField1N q else
  if s=2 then slotField2N q else
  if s=3 then slotField3N q else
  if s=4 then slotField4N q else
  if s=5 then slotField5N q else
  if s=6 then slotField6N q else
  if s=7 then slotField7N q else
  if s=8 then slotField8N q else
  zeroF

theorem val3_fieldN (s q : Nat) : val3 (fieldN s q) = candidateField s q := by
  unfold fieldN candidateField
  by_cases h0 : s = 0
  · simp only [h0, ↓reduceIte]; exact slotField0N_ok q
  by_cases h1 : s = 1
  · simp only [h1, ↓reduceIte]; exact slotField1N_ok q
  by_cases h2 : s = 2
  · simp only [h2, ↓reduceIte]; exact slotField2N_ok q
  by_cases h3 : s = 3
  · simp only [h3, ↓reduceIte]; exact slotField3N_ok q
  by_cases h4 : s = 4
  · simp only [h4, ↓reduceIte]; exact slotField4N_ok q
  by_cases h5 : s = 5
  · simp only [h5, ↓reduceIte]; exact slotField5N_ok q
  by_cases h6 : s = 6
  · simp only [h6, ↓reduceIte]; exact slotField6N_ok q
  by_cases h7 : s = 7
  · simp only [h7, ↓reduceIte]; exact slotField7N_ok q
  by_cases h8 : s = 8
  · simp only [h8, ↓reduceIte]; exact slotField8N_ok q
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
  exact val3_zeroF

def edgeCodeN (i : Nat) : Nat := FastTable.lk2 0 candidateEdgesT i

theorem edgeCodeN_eq : edgeCodeN = edgeCode := by
  funext i
  unfold edgeCodeN edgeCode lk
  rw [candidateEdgesT_eq, FastTable.lk2_ofChunks]

def candidateSlotEdgeCheckN (s i : Nat) : Bool :=
  let c := edgeCodeN i
  checkN s (edgeF c) (edgeG c) (edgeFA c) (edgeFB c) (edgeGA c) (edgeGB c)
    (fieldN s (edgeF c)) (fieldN s (edgeG c))

theorem candidateSlotEdgeCheckN_eq : candidateSlotEdgeCheckN = candidateSlotEdgeCheck := by
  funext s i
  unfold candidateSlotEdgeCheckN candidateSlotEdgeCheck
  rw [edgeCodeN_eq, checkN_eq, val3_fieldN, val3_fieldN]

/-- A block of slot checks from its fraction form. -/
theorem slotBlock_of_N (l : List Nat)
    (h : l.all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheckN s i)) = true) :
    l.all (fun i => (List.range 9).all (fun s => candidateSlotEdgeCheck s i)) = true := by
  rw [← candidateSlotEdgeCheckN_eq]; exact h

end

end ConvexUnfolding.SectionJ.Registered.SlotFrac
