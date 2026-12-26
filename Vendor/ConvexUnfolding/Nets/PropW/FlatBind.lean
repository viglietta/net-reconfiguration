module

public import ConvexUnfolding.Nets.PropW.BindData
public import ConvexUnfolding.Nets.PropW.FlatSepA
public import ConvexUnfolding.Nets.Body.Closed
public import ConvexUnfolding.Nets.PropW.LocalComb

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, item 1: binding of the flat layouts to the reference footprints and to W2's local faces

Module `ConvexUnfolding.Nets.PropW.FlatBind`, namespace `ConvexUnfolding.SectionI.PropW.FlatBind`.

The flat layouts of `ConvexUnfolding.Nets.PropW.FlatData` (assemblies A and B of `e0`, used by `flatA_disjoint`,
`flatB_disjoint`) were generated from the Python constructor at one input. This module proves,
by kernel checks on fixed tables, that they are exactly what the Lean reference says, for every input:

* `fpT_ok`: the footprint numerators in `BindData.fpT` are the table `Cert.vtab`
  (so `RefSem.footTable j = fpT[j]/dx`, `footTable_lk`);
* `bindA`, `bindB`: every source-free face `i` of A (`i < 1748`) and of B (`i < 49`) is
  - the local face `locA i` (resp. `locB i`) of W2's part `partR 0` (resp. `partR 2`), `3 ≤ locA i < 1800`,
  - with corner labels `labA i` (unshifted, `< 901`) whose sorted triple is the sorted triple of the
    source-free reference face `ExteriorMesh.F0 (locA i - 3)`,
  - and every corner's flat point `flatQ (pt c) = pt c / den` equals `pieceMap k (footTable j)`: the footprint
    itself in the upper piece (`k = 0`), its reflection `reflQ` in the rim `rimOf k` in the lower component
    `L_(k-1)` (`k ≥ 1`), `k` being `FlatData`'s piece of the face;
* `locA_mono`, `locB_mono`: the face maps are strictly increasing (hence injective);
* `bindA_reference`, `bindB_reference`: the same with `footTable j` replaced by the footprint
  `Ext.refP o (sourceShift N j)` of the actual reference `o = Con.reference H x` of every valid input
  (REF's `footprint_reference`).

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.FlatBind

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatData
open ConvexUnfolding.SectionI.PropW.BindData ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.SectionH.FixedSupport
open ConvexUnfolding.SectionI.PropW.TreeCert (lk2 shape64 flatten_getD')

set_option maxRecDepth 20000

/-! ### The footprint table -/

/-- The footprint numerators. -/
def fpI (j : Nat) : Int × Int :=
  match Cert.vtab[j]? with
  | some r => (r.x.val, r.y.val)
  | none => (0,0)

theorem fpT_ok : (shape64 fpT && fpT.flatten==Cert.vtab.map (fun r => (r.x.val, r.y.val)))=true := by
  decide +kernel

theorem lk_fpT (j : Nat) : lk (0,0) fpT j=fpI j := by
  have h := fpT_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have e : lk (0,0) fpT j=lk2 fpT (0,0) j := rfl
  rw [e, ← flatten_getD' fpT h.1, h.2, List.getD_eq_getElem?_getD, List.getElem?_map]
  unfold fpI
  cases Cert.vtab[j]? <;> rfl

theorem footTable_lk (j : Nat) :
    Con.RefSem.footTable j=(((lk (0,0) fpT j).1 : Rat)*(1/(Cert.glob.dx : Rat)),
      ((lk (0,0) fpT j).2 : Rat)*(1/(Cert.glob.dx : Rat))) := by
  rw [lk_fpT]
  unfold Con.RefSem.footTable fpI
  cases Cert.vtab[j]? <;> simp

theorem dx_pos : 0<Cert.glob.dx := by decide

theorem den_pos : 0<denB := by decide

/-! ### Flat points, reflections, and the corner check -/

/-- A `FlatData` integer point as a layout point. -/
def flatQ (V : IPt) : Point Rat := ((V.1 : Rat)/(denB : Rat), (V.2 : Rat)/(denB : Rat))

/-- Reflection of `p` in the line through `a`, `b`. -/
def reflQ (a b p : Point Rat) : Point Rat :=
  let e1 := b.1-a.1
  let e2 := b.2-a.2
  let d1 := p.1-a.1
  let d2 := p.2-a.2
  let s := 2*(d1*e1+d2*e2)/(e1*e1+e2*e2)
  (a.1+s*e1-d1, a.2+s*e2-d2)

/-- The rim (unshifted labels) of piece `k ≥ 1`, i.e. of the lower component `L_(k-1)`. -/
def rimOf (k : Nat) : Nat × Nat := rimT.getD (k-1) (0,0)

/-- Placement of piece `k`: identity on the upper footprint, reflection in the rim otherwise. -/
def pieceMap (k : Nat) (p : Point Rat) : Point Rat :=
  if k=0 then p else reflQ (Con.RefSem.footTable (rimOf k).1) (Con.RefSem.footTable (rimOf k).2) p

/-- Kernel check of one corner: `dx·V = den·F_j` (`k = 0`), or the integer reflection identity. -/
def cornerOK (k : Nat) (V : IPt) (j : Nat) : Bool :=
  let F := lk (0,0) fpT j
  let dx : Int := (Cert.glob.dx : Int)
  if k=0 then dx*V.1==denB*F.1 && dx*V.2==denB*F.2
  else
    let A := lk (0,0) fpT (rimOf k).1
    let B := lk (0,0) fpT (rimOf k).2
    let E1 := B.1-A.1
    let E2 := B.2-A.2
    let D1 := F.1-A.1
    let D2 := F.2-A.2
    let ee := E1*E1+E2*E2
    let s := 2*(D1*E1+D2*E2)
    ee != 0 && ee*(dx*V.1-denB*A.1)==denB*(s*E1-ee*D1) && ee*(dx*V.2-denB*A.2)==denB*(s*E2-ee*D2)

theorem upper_key (V F den dx : Rat) (hden : den≠0) (hdx : dx≠0) (h : dx*V=den*F) :
    V/den=F*(1/dx) := by grind

theorem refl_key (V A E1 E2 D1 D2 den dx : Rat) (hden : den≠0) (hdx : dx≠0) (hee : E1*E1+E2*E2≠0)
    (h : (E1*E1+E2*E2)*(dx*V-den*A)=den*(2*(D1*E1+D2*E2)*E1-(E1*E1+E2*E2)*D1)) :
    V/den=A*(1/dx)+2*(D1*(1/dx)*(E1*(1/dx))+D2*(1/dx)*(E2*(1/dx)))/
      (E1*(1/dx)*(E1*(1/dx))+E2*(1/dx)*(E2*(1/dx)))*(E1*(1/dx))-D1*(1/dx) := by grind

theorem cornerOK_sound (k : Nat) (V : IPt) (j : Nat) (h : cornerOK k V j=true) :
    flatQ V=pieceMap k (Con.RefSem.footTable j) := by
  have hden : (denB : Rat)≠0 := by
    have := den_pos; intro h0; have : denB=0 := by exact_mod_cast h0
    omega
  have hdx : (Cert.glob.dx : Rat)≠0 := by
    have := dx_pos; intro h0; have : Cert.glob.dx=0 := by exact_mod_cast h0
    omega
  unfold cornerOK at h
  unfold pieceMap flatQ
  rw [footTable_lk]
  by_cases hk : k=0
  · simp only [hk, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    have c1 : (Cert.glob.dx : Rat)*(V.1 : Rat)=(denB : Rat)*((lk (0,0) fpT j).1 : Rat) := by
      exact_mod_cast h1
    have c2 : (Cert.glob.dx : Rat)*(V.2 : Rat)=(denB : Rat)*((lk (0,0) fpT j).2 : Rat) := by
      exact_mod_cast h2
    exact Prod.ext (upper_key _ _ _ _ hden hdx c1) (upper_key _ _ _ _ hden hdx c2)
  · simp only [hk, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h ⊢
    obtain ⟨⟨hee, h1⟩, h2⟩ := h
    rw [footTable_lk, footTable_lk]
    unfold reflQ
    generalize lk (0,0) fpT (rimOf k).1=A at hee h1 h2 ⊢
    generalize lk (0,0) fpT (rimOf k).2=B at hee h1 h2 ⊢
    generalize lk (0,0) fpT j=F at hee h1 h2 ⊢
    have hee' : ((B.1 : Rat)-(A.1 : Rat))*((B.1 : Rat)-(A.1 : Rat))+((B.2 : Rat)-(A.2 : Rat))*((B.2 : Rat)-(A.2 : Rat))≠0 := by
      intro h0; apply hee; exact_mod_cast h0
    have c1 : (((B.1 : Rat)-(A.1 : Rat))*((B.1 : Rat)-(A.1 : Rat))+((B.2 : Rat)-(A.2 : Rat))*((B.2 : Rat)-(A.2 : Rat)))*
        ((Cert.glob.dx : Rat)*(V.1 : Rat)-(denB : Rat)*(A.1 : Rat))=(denB : Rat)*(2*(((F.1 : Rat)-(A.1 : Rat))*((B.1 : Rat)-(A.1 : Rat))+
        ((F.2 : Rat)-(A.2 : Rat))*((B.2 : Rat)-(A.2 : Rat)))*((B.1 : Rat)-(A.1 : Rat))-(((B.1 : Rat)-(A.1 : Rat))*((B.1 : Rat)-(A.1 : Rat))+
        ((B.2 : Rat)-(A.2 : Rat))*((B.2 : Rat)-(A.2 : Rat)))*((F.1 : Rat)-(A.1 : Rat))) := by exact_mod_cast h1
    have c2 : (((B.1 : Rat)-(A.1 : Rat))*((B.1 : Rat)-(A.1 : Rat))+((B.2 : Rat)-(A.2 : Rat))*((B.2 : Rat)-(A.2 : Rat)))*
        ((Cert.glob.dx : Rat)*(V.2 : Rat)-(denB : Rat)*(A.2 : Rat))=(denB : Rat)*(2*(((F.1 : Rat)-(A.1 : Rat))*((B.1 : Rat)-(A.1 : Rat))+
        ((F.2 : Rat)-(A.2 : Rat))*((B.2 : Rat)-(A.2 : Rat)))*((B.2 : Rat)-(A.2 : Rat))-(((B.1 : Rat)-(A.1 : Rat))*((B.1 : Rat)-(A.1 : Rat))+
        ((B.2 : Rat)-(A.2 : Rat))*((B.2 : Rat)-(A.2 : Rat)))*((F.2 : Rat)-(A.2 : Rat))) := by exact_mod_cast h2
    have hee2 : ((B.2 : Rat)-(A.2 : Rat))*((B.2 : Rat)-(A.2 : Rat))+((B.1 : Rat)-(A.1 : Rat))*((B.1 : Rat)-(A.1 : Rat))≠0 := by
      intro h0; apply hee'; grind
    refine Prod.ext ?_ ?_
    · have := refl_key (V.1 : Rat) (A.1 : Rat) ((B.1 : Rat)-(A.1 : Rat)) ((B.2 : Rat)-(A.2 : Rat))
        ((F.1 : Rat)-(A.1 : Rat)) ((F.2 : Rat)-(A.2 : Rat)) (denB : Rat) (Cert.glob.dx : Rat) hden hdx hee' c1
      simp only at this ⊢
      grind
    · have := refl_key (V.2 : Rat) (A.2 : Rat) ((B.2 : Rat)-(A.2 : Rat)) ((B.1 : Rat)-(A.1 : Rat))
        ((F.2 : Rat)-(A.2 : Rat)) ((F.1 : Rat)-(A.1 : Rat)) (denB : Rat) (Cert.glob.dx : Rat) hden hdx hee2 (by grind)
      simp only at this ⊢
      grind

/-! ### The face check -/

/-- One face: local id in W2's part `r`, label triple = the reference face, corners = placed footprints. -/
def faceBindOK (r : Nat) (fs : List Nat) (face : Nat → Tri3) (info : Nat → Nat × Nat) (loc : Nat → Nat)
    (lab : Nat → Tri3) : Bool :=
  fs.all fun i =>
    decide (3≤loc i) && decide (loc i<1800) && LocalComb.Lf (loc i)==r &&
    Ext.sortTri (lab i)==Ext.sortTri (SectionH.CountingExterior.ExteriorMesh.lk 64
      SectionH.CountingExterior.ExteriorMesh.CF (0,0,0) (loc i-3)) &&
    decide ((lab i).1<901) && decide ((lab i).2.1<901) && decide ((lab i).2.2<901) &&
    cornerOK (info i).1 (pt (face i).1) (lab i).1 && cornerOK (info i).1 (pt (face i).2.1) (lab i).2.1 &&
    cornerOK (info i).1 (pt (face i).2.2) (lab i).2.2

/-- Strict increase of a face map on `[0, n]`. -/
def monoOK (loc : Nat → Nat) (n : Nat) : Bool := (List.range n).all fun i => decide (loc i<loc (i+1))

/-- What `faceBindOK` gives for one face. -/
def Bound (r : Nat) (face : Nat → Tri3) (info : Nat → Nat × Nat) (loc : Nat → Nat) (lab : Nat → Tri3)
    (i : Nat) : Prop :=
  3≤loc i ∧ loc i<1800 ∧ loc i ∈ LocalComb.partR r ∧
  Ext.sortTri (lab i)=Ext.sortTri (SectionH.CountingExterior.ExteriorMesh.F0 (loc i-3)) ∧
  (lab i).1<901 ∧ (lab i).2.1<901 ∧ (lab i).2.2<901 ∧
  flatQ (pt (face i).1)=pieceMap (info i).1 (Con.RefSem.footTable (lab i).1) ∧
  flatQ (pt (face i).2.1)=pieceMap (info i).1 (Con.RefSem.footTable (lab i).2.1) ∧
  flatQ (pt (face i).2.2)=pieceMap (info i).1 (Con.RefSem.footTable (lab i).2.2)

theorem faceBindOK_sound (r : Nat) (fs : List Nat) (face info loc lab)
    (h : faceBindOK r fs face info loc lab=true) (i : Nat) (hi : i ∈ fs) : Bound r face info loc lab i := by
  have H := List.all_eq_true.mp h i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h3, h1800⟩, hL⟩, hs⟩, j1⟩, j2⟩, j3⟩, c1⟩, c2⟩, c3⟩ := H
  refine ⟨h3, h1800, ?_, ?_, j1, j2, j3, cornerOK_sound _ _ _ c1, cornerOK_sound _ _ _ c2,
    cornerOK_sound _ _ _ c3⟩
  · unfold LocalComb.partR
    exact List.mem_filter.mpr ⟨List.mem_range.mpr h1800, by simp [hL]⟩
  · rw [hs, SectionH.CountingExterior.ExteriorMesh.lkF]

theorem monoOK_sound (loc : Nat → Nat) (n : Nat) (h : monoOK loc n=true) :
    ∀ i i', i<i' → i' ≤ n → loc i<loc i' := by
  intro i i' hii' hi'
  induction i' with
  | zero => omega
  | succ k ih =>
    have hk := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hk
    by_cases e : i=k
    · subst e; exact hk
    · exact Nat.lt_trans (ih (by omega) (by omega)) hk

/-! ### Assembly A (1,748 source-free faces) and B (49 faces) -/

def locA (i : Nat) : Nat := lk 0 locAT i
def labA (i : Nat) : Tri3 := lk (0,0,0) labAT i
def locB (i : Nat) : Nat := lk 0 locBT i
def labB (i : Nat) : Tri3 := lk (0,0,0) labBT i

def bA0 : List Nat := List.range' 0 600
def bA1 : List Nat := List.range' 600 600
def bA2 : List Nat := List.range' 1200 548

theorem bindA0 : faceBindOK 0 bA0 faceA' infoA' locA labA=true := by decide +kernel
theorem bindA1 : faceBindOK 0 bA1 faceA' infoA' locA labA=true := by decide +kernel
theorem bindA2 : faceBindOK 0 bA2 faceA' infoA' locA labA=true := by decide +kernel
theorem bindB0 : faceBindOK 2 (List.range 49) faceB' infoB' locB labB=true := by decide +kernel
theorem monoA : monoOK locA 1747=true := by decide +kernel
theorem monoB : monoOK locB 48=true := by decide +kernel

/-- **Binding of assembly A.** -/
theorem bindA (i : Nat) (hi : i<1748) : Bound 0 faceA' infoA' locA labA i := by
  by_cases h0 : i<600
  · exact faceBindOK_sound 0 _ _ _ _ _ bindA0 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : i<1200
  · exact faceBindOK_sound 0 _ _ _ _ _ bindA1 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  · exact faceBindOK_sound 0 _ _ _ _ _ bindA2 i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

/-- **Binding of assembly B** (without Tm). -/
theorem bindB (i : Nat) (hi : i<49) : Bound 2 faceB' infoB' locB labB i :=
  faceBindOK_sound 2 _ _ _ _ _ bindB0 i (List.mem_range.mpr hi)

theorem locA_mono : ∀ i i', i<i' → i'<1748 → locA i<locA i' :=
  fun i i' h h' => monoOK_sound locA 1747 monoA i i' h (by omega)

theorem locB_mono : ∀ i i', i<i' → i'<49 → locB i<locB i' :=
  fun i i' h h' => monoOK_sound locB 48 monoB i i' h (by omega)

/-! ### The footprints of the actual reference (every valid input) -/

theorem notSrc_shift' (N j : Nat) : Ext.NotSrc N (SectionC.FixedGuardConstruction.sourceShift N j) := by
  unfold Ext.NotSrc SectionC.FixedGuardConstruction.sourceShift
  split <;> omega

/-- The footprint of label `j` of the actual reference is the table value. -/
theorem refP_shift (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (h : Con.reference H x=some o) (j : Nat) :
    Ext.refP o (SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) j)=Con.RefSem.footTable j := by
  rw [Con.RefSem.footprint_reference H x src hx o h _ (notSrc_shift' _ j), Con.RefSem.unshift_shift]

/-- **A, at the actual reference:** every corner of a source-free face of A is its piece placement of the
footprint `Ext.refP o (sourceShift N j)` of its label. -/
theorem bindA_reference (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (h : Con.reference H x=some o) (i : Nat) (hi : i<1748) :
    let sh := SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x)
    flatQ (pt (faceA' i).1)=pieceMap (infoA' i).1 (Ext.refP o (sh (labA i).1)) ∧
    flatQ (pt (faceA' i).2.1)=pieceMap (infoA' i).1 (Ext.refP o (sh (labA i).2.1)) ∧
    flatQ (pt (faceA' i).2.2)=pieceMap (infoA' i).1 (Ext.refP o (sh (labA i).2.2)) := by
  obtain ⟨-, -, -, -, -, -, -, e1, e2, e3⟩ := bindA i hi
  simp only [refP_shift H x src hx o h]
  exact ⟨e1, e2, e3⟩

/-- **B, at the actual reference.** -/
theorem bindB_reference (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (h : Con.reference H x=some o) (i : Nat) (hi : i<49) :
    let sh := SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x)
    flatQ (pt (faceB' i).1)=pieceMap (infoB' i).1 (Ext.refP o (sh (labB i).1)) ∧
    flatQ (pt (faceB' i).2.1)=pieceMap (infoB' i).1 (Ext.refP o (sh (labB i).2.1)) ∧
    flatQ (pt (faceB' i).2.2)=pieceMap (infoB' i).1 (Ext.refP o (sh (labB i).2.2)) := by
  obtain ⟨-, -, -, -, -, -, -, e1, e2, e3⟩ := bindB i hi
  simp only [refP_shift H x src hx o h]
  exact ⟨e1, e2, e3⟩

end ConvexUnfolding.SectionI.PropW.FlatBind
