module

public import ConvexUnfolding.Nets.PropW.FieldAlg
public import ConvexUnfolding.Nets.PropW.TreeData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, G2: the first-order field of the two assemblies and the row binding

Module `ConvexUnfolding.Nets.PropW.FieldRun`, namespace `ConvexUnfolding.SectionI.PropW.Rows`.

Definitions (on the flat layout of W's `ConvexUnfolding.Nets.PropW.FlatData`, integer coordinates `pt`; rows are invariant under
the scaling `p ↦ p/den`):
* `fieldRun fc zf steps U`: W3's local recurrence `U(c) = U(a) + z₁ (b − a) + z (U(b) − U(a))` along a list of
  tree steps, with `z = footRatio` of the layout triangle (signed determinant) and `z₁ = zf step`;
  the root step (`g = f`) has `U = 0` at its two hinge corners;
* `zOf fc H`: `z₁ = firstRatio` of the step for vertex heights `H`; `hgt θ`: the heights `(c + θ_p d)/dh` of
  `TreeData.hgtT` in the box parameters `θ = (t0, t1, t2, t3, h_a)`;
* the eleven slot first ratios `zS fc σ` (`σ = 0`: constant, `1..5`: linear in `θ_p`, `6..10`: quadratic);
* `rowVal`: the row `±(det(dE, w) + det(E, dW))` of a packed row record; `vrowVal`: a virtual row `det(q, dW)`.

Proved:
* `fieldRun_add`, `fieldRun_smul`, `fieldRun_zero`, `fieldRun_congr`: the run is linear in `z₁`;
* **`field_split`**: if every step's corners carry at most the step's parameter (`pfOK`), the field at `θ`
  is `U_C + Σ_p (θ_p U_{L,p} + θ_p² U_{Q,p})`, and `row_split` for the rows;
* the kernel checker `slotOK` and its soundness `slotOK_sound` (pure rows, eta rows, virtual rows).

Nothing here is evaluated on data; the kernel checks are in `ConvexUnfolding.Nets.PropW.SlotsB`, `ConvexUnfolding.Nets.PropW.SlotsA*`.
-/

@[expose] public section

noncomputable section

namespace ConvexUnfolding.SectionI.PropW.Rows

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatData
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity

/-! ## Geometry and heights -/

abbrev Step := Nat × Nat × Nat × Nat × Nat × Nat × Nat

/-- Decoding of a packed tree step `g + 2048(f + 2048(ka + 3(kb + 3(fa + 3(fb + 3 pf)))))`. -/
def decStep (c : Nat) : Step :=
  (c%2048, c/2048%2048, c/4194304%3, c/12582912%3, c/37748736%3, c/113246208%3, c/339738624)

def stepsA : List Step := trA.flatten.map decStep
def stepsB : List Step := trB.flatten.map decStep

def sG (s : Step) : Nat := s.1
def sF (s : Step) : Nat := s.2.1
def sKa (s : Step) : Nat := s.2.2.1
def sKb (s : Step) : Nat := s.2.2.2.1
def sFa (s : Step) : Nat := s.2.2.2.2.1
def sFb (s : Step) : Nat := s.2.2.2.2.2.1
def sPf (s : Step) : Nat := s.2.2.2.2.2.2
def sKc (s : Step) : Nat := 3-sKa s-sKb s

def cornerId (t : Tri3) (k : Nat) : Nat := if k = 0 then t.1 else if k = 1 then t.2.1 else t.2.2

/-- Faces of assembly A and B (W's tables). -/
def fcA (g : Nat) : Tri3 := FlatSep.faceA' g
def fcB (g : Nat) : Tri3 := lk (0,0,0) FlatData.faceB g

/-- Layout corner `k` of face `g` (integer coordinates `den·p`). -/
def cpt (fc : Nat → Tri3) (g k : Nat) : Point Rat := toQ (FlatSep.pt (cornerId (fc g) k))
/-- Vertex id of corner `k` of face `g`. -/
def cid (fc : Nat → Tri3) (g k : Nat) : Nat := cornerId (fc g) k

/-- Zigzag decoding `2z ↦ z`, `−2z−1 ↦ … ` (`2n ↦ n`, `2n+1 ↦ −n−1`). -/
def zz (n : Nat) : Int := if n%2 = 0 then ((n/2 : Nat) : Int) else -((n/2 : Nat) : Int)-1

def labOf (i : Nat) : Nat := lk 0 labT i
def hC (i : Nat) : Rat := (zz (lk 0 hgtT (3*labOf i)) : Rat)/(dhC : Rat)
def hP (i : Nat) : Nat := lk 0 hgtT (3*labOf i+1)
def hD (i : Nat) : Rat := (zz (lk 0 hgtT (3*labOf i+2)) : Rat)/(dhC : Rat)
/-- Heights in the box parameters `θ`. -/
def hgt (θ : Nat → Rat) (i : Nat) : Rat := hC i+θ (hP i)*hD i
/-- The `θ_p`-slope of vertex `i` (zero unless its parameter is `p`). -/
def slope (p i : Nat) : Rat := if hP i = p then hD i else 0

/-- Edge vectors, ratio and first ratio of a step (corner order `ka, kb, kc`). -/
def uS (fc : Nat → Tri3) (s : Step) : Point Rat := sub (cpt fc (sG s) (sKb s)) (cpt fc (sG s) (sKa s))
def vS (fc : Nat → Tri3) (s : Step) : Point Rat := sub (cpt fc (sG s) (sKc s)) (cpt fc (sG s) (sKa s))
def zS0 (fc : Nat → Tri3) (s : Step) : Point Rat := footRatio (uS fc s) (vS fc s) (pdet (uS fc s) (vS fc s))
def incA (fc : Nat → Tri3) (H : Nat → Rat) (s : Step) : Rat := H (cid fc (sG s) (sKb s))-H (cid fc (sG s) (sKa s))
def incB (fc : Nat → Tri3) (H : Nat → Rat) (s : Step) : Rat := H (cid fc (sG s) (sKc s))-H (cid fc (sG s) (sKa s))
def zOf (fc : Nat → Tri3) (H : Nat → Rat) (s : Step) : Point Rat :=
  firstRatio (uS fc s) (vS fc s) (incA fc H s) (incB fc H s) (pdet (uS fc s) (vS fc s))

/-- Slot first ratios: `σ = 0` constant, `σ = 1+p` linear in `θ_p`, `σ = 6+p` quadratic in `θ_p`. -/
def zS (fc : Nat → Tri3) (σ : Nat) (s : Step) : Point Rat :=
  if σ = 0 then zOf fc hC s
  else if σ ≤ 5 then (if sPf s = σ-1 then
      firstPolar (uS fc s) (vS fc s) (incA fc hC s) (incB fc hC s) (incA fc (slope (σ-1)) s)
        (incB fc (slope (σ-1)) s) (pdet (uS fc s) (vS fc s)) else (0,0))
  else (if sPf s = σ-6 then zOf fc (slope (σ-6)) s else (0,0))

/-! ## The run -/

def zeroF : Nat → Nat → Point Rat := fun _ _ => (0,0)
def addF (U V : Nat → Nat → Point Rat) : Nat → Nat → Point Rat := fun h k => add (U h k) (V h k)
def smulF (c : Rat) (U : Nat → Nat → Point Rat) : Nat → Nat → Point Rat := fun h k => smul c (U h k)

def newVals (ka kb : Nat) (Ua Ub Uc : Point Rat) (k : Nat) : Point Rat :=
  if k = ka then Ua else if k = kb then Ub else Uc

def hingeA (U : Nat → Nat → Point Rat) (s : Step) : Point Rat := if sG s = sF s then (0,0) else U (sF s) (sFa s)
def hingeB (U : Nat → Nat → Point Rat) (s : Step) : Point Rat := if sG s = sF s then (0,0) else U (sF s) (sFb s)

def runStep (fc : Nat → Tri3) (zf : Step → Point Rat) (U : Nat → Nat → Point Rat) (s : Step) :
    Nat → Nat → Point Rat :=
  fun h k => if h = sG s then
      newVals (sKa s) (sKb s) (hingeA U s) (hingeB U s)
        (fstep (zS0 fc s) (zf s) (uS fc s) (hingeA U s) (hingeB U s)) k
    else U h k

def fieldRun (fc : Nat → Tri3) (zf : Step → Point Rat) (ss : List Step) (U : Nat → Nat → Point Rat) :
    Nat → Nat → Point Rat := ss.foldl (runStep fc zf) U

theorem add_zero_pt : add ((0:Rat),(0:Rat)) (0,0) = ((0:Rat),(0:Rat)) := by
  apply Prod.ext <;> simp only [add_fst', add_snd'] <;> grind

theorem smul_zero_pt (c : Rat) : smul c ((0:Rat),(0:Rat)) = ((0:Rat),(0:Rat)) := by
  apply Prod.ext <;> simp only [smul_fst', smul_snd'] <;> grind

theorem fstep_add (z z1 z2 u Ua Ub Va Vb : Point Rat) :
    fstep z (add z1 z2) u (add Ua Va) (add Ub Vb) = add (fstep z z1 u Ua Ub) (fstep z z2 u Va Vb) := by
  unfold fstep
  apply Prod.ext <;> simp only [add_fst', add_snd', cmul_fst', cmul_snd', sub_fst', sub_snd'] <;> grind

theorem fstep_smul (z z1 u Ua Ub : Point Rat) (c : Rat) :
    fstep z (smul c z1) u (smul c Ua) (smul c Ub) = smul c (fstep z z1 u Ua Ub) := by
  unfold fstep
  apply Prod.ext <;> simp only [add_fst', add_snd', cmul_fst', cmul_snd', sub_fst', sub_snd', smul_fst',
    smul_snd'] <;> grind

theorem runStep_add (fc : Nat → Tri3) (z1 z2 : Step → Point Rat) (U V : Nat → Nat → Point Rat) (s : Step) :
    runStep fc (fun t => add (z1 t) (z2 t)) (addF U V) s = addF (runStep fc z1 U s) (runStep fc z2 V s) := by
  funext h k
  unfold runStep addF
  by_cases hh : h = sG s
  · simp only [hh, ite_true]
    have ea : hingeA (fun h k => add (U h k) (V h k)) s = add (hingeA U s) (hingeA V s) := by
      unfold hingeA; split <;> simp only [add_zero_pt]
    have eb : hingeB (fun h k => add (U h k) (V h k)) s = add (hingeB U s) (hingeB V s) := by
      unfold hingeB; split <;> simp only [add_zero_pt]
    rw [ea, eb, fstep_add]
    unfold newVals; split
    · rfl
    · split <;> rfl
  · simp only [hh, ite_false]

theorem runStep_smul (fc : Nat → Tri3) (zf : Step → Point Rat) (c : Rat) (U : Nat → Nat → Point Rat) (s : Step) :
    runStep fc (fun t => smul c (zf t)) (smulF c U) s = smulF c (runStep fc zf U s) := by
  funext h k
  unfold runStep smulF
  by_cases hh : h = sG s
  · simp only [hh, ite_true]
    have ea : hingeA (fun h k => smul c (U h k)) s = smul c (hingeA U s) := by
      unfold hingeA; split <;> simp only [smul_zero_pt]
    have eb : hingeB (fun h k => smul c (U h k)) s = smul c (hingeB U s) := by
      unfold hingeB; split <;> simp only [smul_zero_pt]
    rw [ea, eb, fstep_smul]
    unfold newVals; split
    · rfl
    · split <;> rfl
  · simp only [hh, ite_false]

theorem fieldRun_add (fc : Nat → Tri3) (z1 z2 : Step → Point Rat) :
    ∀ (ss : List Step) (U V : Nat → Nat → Point Rat),
      fieldRun fc (fun t => add (z1 t) (z2 t)) ss (addF U V) = addF (fieldRun fc z1 ss U) (fieldRun fc z2 ss V)
  | [], _, _ => rfl
  | s :: ss, U, V => by
    show fieldRun fc _ ss (runStep fc _ (addF U V) s) = addF (fieldRun fc z1 ss (runStep fc z1 U s))
      (fieldRun fc z2 ss (runStep fc z2 V s))
    rw [runStep_add]; exact fieldRun_add fc z1 z2 ss _ _

theorem fieldRun_smul (fc : Nat → Tri3) (zf : Step → Point Rat) (c : Rat) :
    ∀ (ss : List Step) (U : Nat → Nat → Point Rat),
      fieldRun fc (fun t => smul c (zf t)) ss (smulF c U) = smulF c (fieldRun fc zf ss U)
  | [], _ => rfl
  | s :: ss, U => by
    show fieldRun fc _ ss (runStep fc _ (smulF c U) s) = smulF c (fieldRun fc zf ss (runStep fc zf U s))
    rw [runStep_smul]; exact fieldRun_smul fc zf c ss _

theorem fieldRun_congr (fc : Nat → Tri3) (z1 z2 : Step → Point Rat) :
    ∀ (ss : List Step) (U : Nat → Nat → Point Rat), (∀ s ∈ ss, z1 s = z2 s) →
      fieldRun fc z1 ss U = fieldRun fc z2 ss U
  | [], _, _ => rfl
  | s :: ss, U, h => by
    show fieldRun fc z1 ss (runStep fc z1 U s) = fieldRun fc z2 ss (runStep fc z2 U s)
    have e : runStep fc z1 U s = runStep fc z2 U s := by
      unfold runStep; rw [h s (List.mem_cons_self ..)]
    rw [e]; exact fieldRun_congr fc z1 z2 ss _ (fun t ht => h t (List.mem_cons_of_mem _ ht))

theorem addF_zero : addF zeroF zeroF = zeroF := by
  funext h k; exact add_zero_pt

theorem smulF_zero (c : Rat) : smulF c zeroF = zeroF := by
  funext h k; exact smul_zero_pt c

/-! ## Slot decomposition of the first ratio -/

/-- The corners of the step carry no parameter other than the step's (`d = 0` or `p = pf`). -/
def pfOK (fc : Nat → Tri3) (s : Step) : Bool :=
  (List.range 3).all (fun k => decide (hD (cid fc (sG s) k) = 0) || decide (hP (cid fc (sG s) k) = sPf s))

theorem hgt_slope (θ : Nat → Rat) (i pf : Nat) (h : decide (hD i = 0) || decide (hP i = pf) = true) :
    hgt θ i = hC i+θ pf*slope pf i := by
  unfold hgt slope
  split
  · next hp => rw [hp]
  · next hp =>
    have h0 : hD i = 0 := by
      cases h1 : decide (hD i = 0) with
      | true => exact of_decide_eq_true h1
      | false => rw [h1] at h; simp only [Bool.false_or, decide_eq_true_eq] at h; exact absurd h hp
    rw [h0]; grind

/-- Sum over the five parameters. -/
def psum5 (f : Nat → Point Rat) : Point Rat := add (f 0) (add (f 1) (add (f 2) (add (f 3) (f 4))))

def combZ (fc : Nat → Tri3) (θ : Nat → Rat) (s : Step) : Point Rat :=
  add (zS fc 0 s) (psum5 (fun p => add (smul (θ p) (zS fc (1+p) s)) (smul (θ p*θ p) (zS fc (6+p) s))))

theorem cid_lt3_cases (k : Nat) (hk : k < 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega

set_option linter.unusedSimpArgs false in
theorem z_split (fc : Nat → Tri3) (θ : Nat → Rat) (s : Step) (hok : pfOK fc s = true) (hpf : sPf s < 5)
    (hka : sKa s < 3) (hkb : sKb s < 3) (hkc : sKc s < 3) :
    zOf fc (hgt θ) s = combZ fc θ s := by
  have hall := List.all_eq_true.mp hok
  have hv : ∀ k, k < 3 → hgt θ (cid fc (sG s) k) = hC (cid fc (sG s) k)+θ (sPf s)*slope (sPf s) (cid fc (sG s) k) :=
    fun k hk => hgt_slope θ _ _ (hall k (List.mem_range.mpr hk))
  have eA : incA fc (hgt θ) s = incA fc hC s+θ (sPf s)*incA fc (slope (sPf s)) s := by
    unfold incA; rw [hv _ hka, hv _ hkb]; grind
  have eB : incB fc (hgt θ) s = incB fc hC s+θ (sPf s)*incB fc (slope (sPf s)) s := by
    unfold incB; rw [hv _ hka, hv _ hkc]; grind
  unfold zOf; rw [eA, eB, firstRatio_split]
  unfold combZ psum5 zS
  have z0 : ∀ c : Rat, smul c ((0:Rat),(0:Rat)) = ((0:Rat),(0:Rat)) := smul_zero_pt
  rcases (show sPf s = 0 ∨ sPf s = 1 ∨ sPf s = 2 ∨ sPf s = 3 ∨ sPf s = 4 by omega) with h|h|h|h|h <;>
    simp only [h, zOf, ite_true, ite_false, z0] <;> (try decide) <;>
    apply Prod.ext <;> simp only [add_fst', add_snd', smul_fst', smul_snd'] <;> grind

/-! ## Rows -/

/-- The row of a comparison of corner `i` of face `a` with corner `j` of face `b` along the edge
`k → k+1` of face `af` (`af = a` if `afb = 0`, else `b`), with sign `+` iff `sg = 1`. -/
def rowVal (fc : Nat → Tri3) (U : Nat → Nat → Point Rat) (a b i j afb k sg : Nat) : Rat :=
  (if sg = 1 then 1 else -1)*
    compRow (sub (cpt fc (if afb = 0 then a else b) ((k+1)%3)) (cpt fc (if afb = 0 then a else b) k))
      (sub (U (if afb = 0 then a else b) ((k+1)%3)) (U (if afb = 0 then a else b) k))
      (sub (cpt fc b j) (cpt fc a i)) (sub (U b j) (U a i))

/-- Virtual row `det(q, U_b(j) − U_a(i))` (common reference vertex). -/
def vrowVal (U : Nat → Nat → Point Rat) (a b i j : Nat) (q : Point Rat) : Rat :=
  compRow q (0,0) (0,0) (sub (U b j) (U a i))

theorem sub_add4 (a b c d : Point Rat) : sub (add a b) (add c d) = add (sub a c) (sub b d) := by
  apply Prod.ext <;> simp only [add_fst', add_snd', sub_fst', sub_snd'] <;> grind

theorem sub_smul2 (c : Rat) (a b : Point Rat) : sub (smul c a) (smul c b) = smul c (sub a b) := by
  apply Prod.ext <;> simp only [smul_fst', smul_snd', sub_fst', sub_snd'] <;> grind

theorem rowVal_add (fc : Nat → Tri3) (U V : Nat → Nat → Point Rat) (a b i j afb k sg : Nat) :
    rowVal fc (addF U V) a b i j afb k sg = rowVal fc U a b i j afb k sg+rowVal fc V a b i j afb k sg := by
  unfold rowVal addF; rw [sub_add4, sub_add4, compRow_add]; grind

theorem rowVal_smul (fc : Nat → Tri3) (c : Rat) (U : Nat → Nat → Point Rat) (a b i j afb k sg : Nat) :
    rowVal fc (smulF c U) a b i j afb k sg = c*rowVal fc U a b i j afb k sg := by
  unfold rowVal smulF; rw [sub_smul2, sub_smul2, compRow_smul]; grind

theorem vrowVal_add (U V : Nat → Nat → Point Rat) (a b i j : Nat) (q : Point Rat) :
    vrowVal (addF U V) a b i j q = vrowVal U a b i j q+vrowVal V a b i j q := by
  unfold vrowVal addF; rw [sub_add4]
  have : ((0:Rat),(0:Rat)) = add (0,0) (0,0) := add_zero_pt.symm
  rw [this, compRow_add]; rw [← this]

theorem vrowVal_smul (c : Rat) (U : Nat → Nat → Point Rat) (a b i j : Nat) (q : Point Rat) :
    vrowVal (smulF c U) a b i j q = c*vrowVal U a b i j q := by
  unfold vrowVal smulF; rw [sub_smul2]
  have : ((0:Rat),(0:Rat)) = smul c (0,0) := (smul_zero_pt c).symm
  rw [this, compRow_smul]; rw [← this]

/-! ## Field split -/

/-- The slot fields. -/
def slotF (fc : Nat → Tri3) (ss : List Step) (σ : Nat) : Nat → Nat → Point Rat := fieldRun fc (zS fc σ) ss zeroF

/-- The field at heights `H`. -/
def fieldAt (fc : Nat → Tri3) (ss : List Step) (H : Nat → Rat) : Nat → Nat → Point Rat := fieldRun fc (zOf fc H) ss zeroF

def combF (fc : Nat → Tri3) (ss : List Step) (θ : Nat → Rat) : Nat → Nat → Point Rat :=
  addF (slotF fc ss 0) (addF (addF (smulF (θ 0) (slotF fc ss 1)) (smulF (θ 0*θ 0) (slotF fc ss 6)))
    (addF (addF (smulF (θ 1) (slotF fc ss 2)) (smulF (θ 1*θ 1) (slotF fc ss 7)))
    (addF (addF (smulF (θ 2) (slotF fc ss 3)) (smulF (θ 2*θ 2) (slotF fc ss 8)))
    (addF (addF (smulF (θ 3) (slotF fc ss 4)) (smulF (θ 3*θ 3) (slotF fc ss 9)))
      (addF (smulF (θ 4) (slotF fc ss 5)) (smulF (θ 4*θ 4) (slotF fc ss 10)))))))

/-- Well-formed steps: parameter `< 5`, corner indices a permutation of `0,1,2`, `pfOK`. -/
def stepsOK (fc : Nat → Tri3) (ss : List Step) : Bool :=
  ss.all (fun s => pfOK fc s && decide (sPf s < 5) && decide (sKa s < 3) && decide (sKb s < 3) &&
    decide (sKa s ≠ sKb s))

theorem lin_run (fc : Nat → Tri3) (ss : List Step) (z1 z2 : Step → Point Rat) :
    fieldRun fc (fun t => add (z1 t) (z2 t)) ss zeroF = addF (fieldRun fc z1 ss zeroF) (fieldRun fc z2 ss zeroF) := by
  rw [← fieldRun_add, addF_zero]

theorem smul_run (fc : Nat → Tri3) (ss : List Step) (zf : Step → Point Rat) (c : Rat) :
    fieldRun fc (fun t => smul c (zf t)) ss zeroF = smulF c (fieldRun fc zf ss zeroF) := by
  rw [← fieldRun_smul, smulF_zero]

/-- **Field split**: the field at the heights `hgt θ` is the slot combination. -/
theorem field_split (fc : Nat → Tri3) (ss : List Step) (hss : stepsOK fc ss = true) (θ : Nat → Rat) :
    fieldAt fc ss (hgt θ) = combF fc ss θ := by
  unfold fieldAt
  have hall := List.all_eq_true.mp hss
  rw [fieldRun_congr fc (zOf fc (hgt θ)) (combZ fc θ) ss zeroF (fun s hs => by
    have h := hall s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact z_split fc θ s h1 h2 h3 h4 (by unfold sKc; omega))]
  unfold combZ psum5 combF slotF
  simp only [lin_run, smul_run]

/-! ## Kernel checker -/

/-- Decoding of a packed row `a + 2048(b + 2048(i + 3(j + 3(afb + 2(k + 3 sg)))))`. -/
def dA (c : Nat) : Nat := c%2048
def dB (c : Nat) : Nat := c/2048%2048
def dI (c : Nat) : Nat := c/4194304%3
def dJ (c : Nat) : Nat := c/12582912%3
def dAf (c : Nat) : Nat := c/37748736%2
def dK (c : Nat) : Nat := c/75497472%3
def dSg (c : Nat) : Nat := c/226492416

def rowC (fc : Nat → Tri3) (U : Nat → Nat → Point Rat) (c : Nat) : Rat :=
  rowVal fc U (dA c) (dB c) (dI c) (dJ c) (dAf c) (dK c) (dSg c)

/-- Lower bound of a pure row in slot `σ`: `μ` in the `t3²` slot, `0` otherwise. -/
def loPure (σ : Nat) : Rat := if σ = 9 then muC else 0

def isLin (σ : Nat) : Bool := decide (1 ≤ σ) && decide (σ ≤ 5)

/-- The slot test: linear slots vanish, the others are at least the lower bound. -/
def slotTest (σ : Nat) (val lo : Rat) : Bool := if isLin σ then decide (val = 0) else decide (lo ≤ val)

abbrev EtaRec := Nat × Nat × Int × Int × Int × Int × Int × Int
abbrev VRow := Nat × Nat × Nat × Nat × Int × Int × Nat × Int × Int × Int × Int × Int × Int

/-- Mantissa of an eta record in slot `σ` (`σ = 0`: constant; `σ = 6+p`: `Q_p`). -/
def etaM (e : EtaRec) (σ : Nat) : Int :=
  if σ = 0 then e.2.2.1 else if σ = 6 then e.2.2.2.1 else if σ = 7 then e.2.2.2.2.1
  else if σ = 8 then e.2.2.2.2.2.1 else if σ = 9 then e.2.2.2.2.2.2.1 else e.2.2.2.2.2.2.2
def etaLo (e : EtaRec) (σ : Nat) : Rat := (etaM e σ : Rat)/((2:Rat)^e.2.1)
def vrM (v : VRow) (σ : Nat) : Int :=
  if σ = 0 then v.2.2.2.2.2.2.2.1 else if σ = 6 then v.2.2.2.2.2.2.2.2.1 else if σ = 7 then v.2.2.2.2.2.2.2.2.2.1
  else if σ = 8 then v.2.2.2.2.2.2.2.2.2.2.1 else if σ = 9 then v.2.2.2.2.2.2.2.2.2.2.2.1 else v.2.2.2.2.2.2.2.2.2.2.2.2
def vrLo (v : VRow) (σ : Nat) : Rat := (vrM v σ : Rat)/((2:Rat)^v.2.2.2.2.2.2.1)
def vrQ (v : VRow) : Point Rat := ((v.2.2.2.2.1 : Rat), (v.2.2.2.2.2.1 : Rat))
def vrC (U : Nat → Nat → Point Rat) (v : VRow) : Rat := vrowVal U v.1 v.2.1 v.2.2.1 v.2.2.2.1 (vrQ v)

/-- The eta records of assembly A (decoded from `etA`, 8 entries each). -/
def etaRec (e : Nat) : EtaRec :=
  (lk 0 etA (8*e), lk 0 etA (8*e+1), zz (lk 0 etA (8*e+2)), zz (lk 0 etA (8*e+3)), zz (lk 0 etA (8*e+4)),
   zz (lk 0 etA (8*e+5)), zz (lk 0 etA (8*e+6)), zz (lk 0 etA (8*e+7)))
def etListA : List EtaRec := (List.range nEtaA).map etaRec
/-- The virtual rows of assembly A (decoded from `vtA`, 13 entries each). -/
def vRec (e : Nat) : VRow :=
  let g := fun m => vtA.getD (13*e+m) 0
  (g 0, g 1, g 2, g 3, zz (g 4), zz (g 5), g 6, zz (g 7), zz (g 8), zz (g 9), zz (g 10), zz (g 11), zz (g 12))
def vrListA : List VRow := (List.range 3).map vRec

def slotOK (fc : Nat → Tri3) (ss : List Step) (rp : List (List Nat)) (et : List EtaRec) (vr : List VRow) (σ : Nat) :
    Bool :=
  let U := slotF fc ss σ
  rp.all (fun ch => ch.all (fun c => slotTest σ (rowC fc U c) (loPure σ))) &&
  et.all (fun e => slotTest σ (rowC fc U e.1) (etaLo e σ)) &&
  vr.all (fun v => slotTest σ (vrC U v) (vrLo v σ))

theorem slotTest_sound (σ : Nat) (val lo : Rat) (h : slotTest σ val lo = true) :
    (isLin σ = true → val = 0) ∧ (isLin σ = false → lo ≤ val) := by
  unfold slotTest at h
  split at h
  · next hl => exact ⟨fun _ => of_decide_eq_true h, fun h' => by rw [hl] at h'; exact absurd h' (by decide)⟩
  · next hl => exact ⟨fun h' => absurd h' hl, fun _ => of_decide_eq_true h⟩

theorem slotOK_sound (fc : Nat → Tri3) (ss : List Step) (rp : List (List Nat)) (et : List EtaRec) (vr : List VRow)
    (σ : Nat) (h : slotOK fc ss rp et vr σ = true) :
    (∀ ch ∈ rp, ∀ c ∈ ch, slotTest σ (rowC fc (slotF fc ss σ) c) (loPure σ) = true) ∧
    (∀ e ∈ et, slotTest σ (rowC fc (slotF fc ss σ) e.1) (etaLo e σ) = true) ∧
    (∀ v ∈ vr, slotTest σ (vrC (slotF fc ss σ) v) (vrLo v σ) = true) := by
  unfold slotOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun ch hch c hc => h.1.1 ch hch c hc, h.1.2, h.2⟩

/-! ## From slot tests to a lower bound of the row at `θ` -/

theorem rowC_add (fc : Nat → Tri3) (U V : Nat → Nat → Point Rat) (c : Nat) :
    rowC fc (addF U V) c = rowC fc U c+rowC fc V c := rowVal_add fc U V _ _ _ _ _ _ _
theorem rowC_smul (fc : Nat → Tri3) (a : Rat) (U : Nat → Nat → Point Rat) (c : Nat) :
    rowC fc (smulF a U) c = a*rowC fc U c := rowVal_smul fc a U _ _ _ _ _ _ _
theorem vrC_add (U V : Nat → Nat → Point Rat) (v : VRow) : vrC (addF U V) v = vrC U v+vrC V v :=
  vrowVal_add U V _ _ _ _ _
theorem vrC_smul (a : Rat) (U : Nat → Nat → Point Rat) (v : VRow) : vrC (smulF a U) v = a*vrC U v :=
  vrowVal_smul a U _ _ _ _ _

theorem sq_nonneg' (x : Rat) : 0 ≤ x*x := by
  rcases (Rat.le_total : (0:Rat) ≤ x ∨ x ≤ 0) with h|h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind); grind

theorem lin_le (x val lo : Rat) (h : lo ≤ val) : x*x*lo ≤ x*x*val :=
  Rat.mul_le_mul_of_nonneg_left h (sq_nonneg' x)

/-- The combination of slot values at `θ` with linear slots zero and the others bounded below. -/
theorem comb_lower (θ : Nat → Rat) (v L : Nat → Rat)
    (hS : ∀ σ, σ < 11 → slotTest σ (v σ) (L σ) = true) :
    L 0+θ 0*θ 0*L 6+θ 1*θ 1*L 7+θ 2*θ 2*L 8+θ 3*θ 3*L 9+θ 4*θ 4*L 10 ≤
      v 0+((θ 0*v 1+θ 0*θ 0*v 6)+((θ 1*v 2+θ 1*θ 1*v 7)+((θ 2*v 3+θ 2*θ 2*v 8)+((θ 3*v 4+θ 3*θ 3*v 9)+
        (θ 4*v 5+θ 4*θ 4*v 10))))) := by
  have lin : ∀ σ, σ < 11 → isLin σ = true → v σ = 0 := fun σ h hl => (slotTest_sound σ _ _ (hS σ h)).1 hl
  have qd : ∀ σ, σ < 11 → isLin σ = false → L σ ≤ v σ := fun σ h hl => (slotTest_sound σ _ _ (hS σ h)).2 hl
  have h1 := lin 1 (by decide) rfl; have h2 := lin 2 (by decide) rfl; have h3 := lin 3 (by decide) rfl
  have h4 := lin 4 (by decide) rfl; have h5 := lin 5 (by decide) rfl
  have q0 := qd 0 (by decide) rfl
  have q6 := lin_le (θ 0) _ _ (qd 6 (by decide) rfl); have q7 := lin_le (θ 1) _ _ (qd 7 (by decide) rfl)
  have q8 := lin_le (θ 2) _ _ (qd 8 (by decide) rfl); have q9 := lin_le (θ 3) _ _ (qd 9 (by decide) rfl)
  have q10 := lin_le (θ 4) _ _ (qd 10 (by decide) rfl)
  rw [h1, h2, h3, h4, h5]; grind

/-- **Row lower bound** for a packed row whose eleven slot tests pass. -/
theorem row_lower (fc : Nat → Tri3) (ss : List Step) (hss : stepsOK fc ss = true) (c : Nat) (L : Nat → Rat)
    (hS : ∀ σ, σ < 11 → slotTest σ (rowC fc (slotF fc ss σ) c) (L σ) = true) (θ : Nat → Rat) :
    L 0+θ 0*θ 0*L 6+θ 1*θ 1*L 7+θ 2*θ 2*L 8+θ 3*θ 3*L 9+θ 4*θ 4*L 10 ≤ rowC fc (fieldAt fc ss (hgt θ)) c := by
  rw [field_split fc ss hss θ]; unfold combF
  simp only [rowC_add, rowC_smul]
  exact comb_lower θ (fun σ => rowC fc (slotF fc ss σ) c) L hS

/-- The same for a virtual row. -/
theorem vrow_lower (fc : Nat → Tri3) (ss : List Step) (hss : stepsOK fc ss = true) (v : VRow) (L : Nat → Rat)
    (hS : ∀ σ, σ < 11 → slotTest σ (vrC (slotF fc ss σ) v) (L σ) = true) (θ : Nat → Rat) :
    L 0+θ 0*θ 0*L 6+θ 1*θ 1*L 7+θ 2*θ 2*L 8+θ 3*θ 3*L 9+θ 4*θ 4*L 10 ≤ vrC (fieldAt fc ss (hgt θ)) v := by
  rw [field_split fc ss hss θ]; unfold combF
  simp only [vrC_add, vrC_smul]
  exact comb_lower θ (fun σ => vrC (slotF fc ss σ) v) L hS

/-- The lower bounds as a W3 row polynomial (`kw = c_s·L₁₀`, `W = h_a²/c_s`). -/
def loPoly (L : Nat → Rat) : RowPoly := ⟨L 0, L 6, L 7, L 8, L 9, csC*L 10⟩

theorem loPoly_eval (L θ : Nat → Rat) (hcs : csC ≠ 0) :
    (loPoly L).eval (θ 0) (θ 1) (θ 2) (θ 3) (θ 4*θ 4/csC) =
      L 0+θ 0*θ 0*L 6+θ 1*θ 1*L 7+θ 2*θ 2*L 8+θ 3*θ 3*L 9+θ 4*θ 4*L 10 := by
  unfold loPoly RowPoly.eval; simp only
  have : csC*L 10*(θ 4*θ 4/csC) = θ 4*θ 4*L 10 := by
    rw [Rat.div_def]; have := Rat.mul_inv_cancel _ hcs; grind
  rw [this]; grind

end ConvexUnfolding.SectionI.PropW.Rows
