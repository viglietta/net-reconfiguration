module

public import ConvexUnfolding.Nets.PropW.Expansion
public import ConvexUnfolding.Nets.Body.Defs
public import ConvexUnfolding.Nets.FixedSupport.FixedSupportAssembly
public import ConvexUnfolding.Nets.Heights.ReliefSelection

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, G2 and G3: definitions and statements

Module `ConvexUnfolding.Nets.PropW.Statement`, namespace `ConvexUnfolding.SectionI.PropW`.

This module contains **definitions only** (no theorem): the objects and the four statements that the
component proves in the later modules (see the design notes):

* G3 (per-face shape-ratio expansion of the final body): `footRatio`, `finalRatio`, `firstRatio`,
  `g3Const`, `FaceAlgebraStatement` (generic, square-root free), `FinalFaceStatement` (the final body of
  `Con.reference H x`, every facet);
* G2 (reference heights and box certificates): `FixedHeightStatement` (Lemma 3 of
  the design notes for the Lean `Con.refPoint` of the 901 fixed vertices, in the closed form of the certified table), `BaselineOK` (Lemma 3 item 1), `RowPoly` and its Lemma 5 quantities,
  `RowLowerStatement`, `rowCertOK`.

Nothing is proved here. -/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionC.DyadicBounds (power)
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open ConvexUnfolding.SectionI.ReliefSelection (nu eta baselineLoad baselineLambda baselineFactor)
open ConvexUnfolding.SectionH.FixedSupport (VRec CGlob DOk RPt)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)

/-! ## Plane helpers -/

def pdot (u v : Point Rat) : Rat := u.1*v.1+u.2*v.2
def psq (u : Point Rat) : Rat := pdot u u
def pdet (u v : Point Rat) : Rat := u.1*v.2-u.2*v.1
/-- `|a v − b u|²`: the first-order term of `|u'×v'|²` for `u' = (u, s a)`, `v' = (v, s b)`. -/
def crossQ (u v : Point Rat) (a b : Rat) : Rat :=
  (a*v.1-b*u.1)*(a*v.1-b*u.1)+(a*v.2-b*u.2)*(a*v.2-b*u.2)
/-- Complex inverse on `ℚ²` (meaningful for `w ≠ 0`). -/
def cinv (w : Point Rat) : Point Rat := (w.1/psq w, -w.2/psq w)

/-! ## G3: shape ratios -/

/-- Footprint ratio `z = (u·v + i D)/|u|²`, with `D = |det(u,v)|` supplied. -/
def footRatio (u v : Point Rat) (D : Rat) : Point Rat := (pdot u v/psq u, D/psq u)

/-- Ratio `z' = (u'·v' + i δ)/|u'|²` of the spatial triangle with edges `u' = (U, s α)`, `v' = (V, s β)`,
`t = s²`, and supplied doubled area `δ`. -/
def finalRatio (U V : Point Rat) (α β t δ : Rat) : Point Rat :=
  ((pdot U V+t*(α*β))/(psq U+t*(α*α)), δ/(psq U+t*(α*α)))

/-- The first-order coefficient `dz'/dt` at `t = 0` (heights `a`, `b` along `u`, `v`). -/
def firstRatio (u v : Point Rat) (a b D : Rat) : Point Rat :=
  ((a*b*psq u-pdot u v*(a*a))/(psq u*psq u),
   (crossQ u v a b/(2*D)*psq u-D*(a*a))/(psq u*psq u))

/-- The constant of the quotient expansion (`iy = 1/y0`). -/
def divConst (c d mX mX1 mY mY1 iy : Rat) : Rat :=
  2*(c*iy+mX*d*(iy*iy)+(mX1*mY+mX*mY1)*(mY1+d)*(iy*iy*iy))

def g3cQ (P : Rat) : Rat := 75*(P*P*P)
def g3mQ (P : Rat) : Rat := 4*(P*P*P*P)
/-- Constant of the square-root-free expansion of the doubled area (`iD = 1/Dmin`). -/
def g3cD (P iD : Rat) : Rat := g3cQ P*iD+g3mQ P*(g3mQ P+g3cQ P)*(iD*iD*iD)/2

/-- The G3 constant: `n1 (z' − z − t z₁) ≤ g3Const P Smin Dmin · e`. -/
def g3Const (P Smin Dmin : Rat) : Rat :=
  divConst (6*P) (6*P) (P*P) (P*P) (P*P) (P*P) (1/Smin)+
  divConst (g3cD P (1/Dmin)) (6*P) (P*P) (g3mQ P*(1/Dmin)/2) (P*P) (P*P) (1/Smin)

/-- **G3a**, generic and square-root free. -/
def FaceAlgebraStatement : Prop :=
  ∀ (u v U V : Point Rat) (a b α β t e δ D P Smin Dmin : Rat),
    1≤P → n1 u≤P → n1 v≤P → a.abs≤P → b.abs≤P → 0<Smin → Smin≤psq u → 0<Dmin → Dmin≤D →
    D*D=pdet u v*pdet u v → 0≤t → t≤1 → t*t≤e → e≤1 →
    n1 (sub U u)≤e → n1 (sub V v)≤e → (α-a).abs≤e → (β-b).abs≤e → 12*P*e≤Smin →
    0≤δ → δ*δ=pdet U V*pdet U V+t*crossQ U V α β →
    n1 (sub (sub (finalRatio U V α β t δ) (footRatio u v D)) (smul t (firstRatio u v a b D)))≤
      g3Const P Smin Dmin*e

/-- Footprint edge vectors and height increments of an evaluated facet. -/
def faceU (F : ConvexUnfolding.SectionC.PointwiseStellarAlgebra.Facet) : Point Rat :=
  (F.p1.x-F.p0.x, F.p1.y-F.p0.y)
def faceV (F : ConvexUnfolding.SectionC.PointwiseStellarAlgebra.Facet) : Point Rat :=
  (F.p2.x-F.p0.x, F.p2.y-F.p0.y)
def faceA (F : ConvexUnfolding.SectionC.PointwiseStellarAlgebra.Facet) : Rat := F.p1.z-F.p0.z
def faceB (F : ConvexUnfolding.SectionC.PointwiseStellarAlgebra.Facet) : Rat := F.p2.z-F.p0.z

/-- **G3c**: every facet of the final body of `Con.reference H x`. `F = f.value t` are the final corners
(unscaled heights; the physical height is `s` times them), `f.value 0` the reference corners, and
`δ = 2·value t (physicalArea f)` the record area of `f`. -/
def FinalFaceStatement : Prop :=
  ∀ (H : W → Nat) (x : W) (src : BinarySource.Source), BinarySource.parse x=some src →
    ∀ (o : SectionD.BinarySourceAssembly.Output), Con.reference H x=some o →
    ∀ (f : ConvexUnfolding.SectionC.LiteralStellarBirth.EFacet), f∈o.facets →
    ∀ (P Smin Dmin D : Rat),
      let t := Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k
      let M := power o.certificate.error*t*t
      let R := f.value 0
      let F := f.value t
      let δ := 2*SectionC.PointwiseEvaluation.value t (SectionC.LiteralBodyCertificate.physicalArea f)
      1≤P → n1 (faceU R)≤P → n1 (faceV R)≤P → (faceA R).abs≤P → (faceB R).abs≤P →
      0<Smin → Smin≤psq (faceU R) → 0<Dmin → Dmin≤D → D*D=pdet (faceU R) (faceV R)*pdet (faceU R) (faceV R) →
      4*M+t*t≤1 → 12*P*(4*M+t*t)≤Smin →
      n1 (sub (sub (finalRatio (faceU F) (faceV F) (faceA F) (faceB F) t δ) (footRatio (faceU R) (faceV R) D))
        (smul t (firstRatio (faceU R) (faceV R) (faceA R) (faceB R) D)))≤g3Const P Smin Dmin*(4*M+t*t)

/-! ## G2a: closed form of the fixed reference heights -/

def toQ3 (p : RPt Rat) : ConvexUnfolding.RationalArea.Q3 := ⟨p.x,p.y,p.z⟩

/-- **G2a** (Lemma 3 in Lean): every fixed vertex of every reference `referenceOf relief x L xi`,
`0 ≤ xi ≤ 1`, is the table point of its label at the box point of `(srcN x, srcT x)`,
with an admissible active-guard profile value `d`. -/
def FixedHeightStatement : Prop :=
  ∀ (x : W) (src : BinarySource.Source), BinarySource.parse x=some src → ∀ (L : Nat) (xi : Rat), 0≤xi → xi≤1 →
    ∀ o, Interface.referenceOf Con.relief x L xi=some o → ∀ j, j<901 →
      ∃ (r : VRec) (d : Rat), SectionH.FixedSupport.Cert.vtab[j]?=some r ∧ DOk SectionH.FixedSupport.Cert.glob r d ∧
        Con.refPoint o (sourceShift (srcN x) j)=
          toQ3 (r.pt SectionH.FixedSupport.Cert.glob (1/(srcT x:Rat)) (Con.boxPoint (srcN x) (srcT x)).1
            (Con.boxPoint (srcN x) (srcT x)).2.1 (Con.boxPoint (srcN x) (srcT x)).2.2.1
            (Con.boxPoint (srcN x) (srcT x)).2.2.2 d)

/-! ## G2b/G2c: baseline window and the Lemma 5 box certificate -/

/-- Lemma 3 item 1: the box coordinate `t` of baseline `i` (relief `r = t/2^350`) has
`ν τ_i + η − η/2^60 < λ_i r²/c_i ≤ ν τ_i + η`. -/
def BaselineOK (T i : Nat) (t : Rat) : Prop :=
  nu*(baselineLoad i:Rat)+eta T-eta T/power 60<baselineLambda i*(t/power 350*(t/power 350)/baselineFactor i) ∧
  baselineLambda i*(t/power 350*(t/power 350)/baselineFactor i)≤nu*(baselineLoad i:Rat)+eta T

/-- Window of the source curvature `W` (prose: `3ν − (256/10^6) η ≤ W ≤ 3ν`). -/
def WWindow (T : Nat) (Wv : Rat) : Prop := 3*nu-(256/1000000)*eta T≤Wv ∧ Wv≤3*nu

/-- A row polynomial in the Lean box parameters: `c + q0 t0² + q1 t1² + q2 t2² + q3 t3² + kw W`. -/
structure RowPoly where
  c : Rat
  q0 : Rat
  q1 : Rat
  q2 : Rat
  q3 : Rat
  kw : Rat
  deriving Repr, DecidableEq

def RowPoly.eval (R : RowPoly) (t0 t1 t2 t3 Wv : Rat) : Rat :=
  R.c+R.q0*(t0*t0)+R.q1*(t1*t1)+R.q2*(t2*t2)+R.q3*(t3*t3)+R.kw*Wv

/-- `b_i = q_i 2^700 c_i/λ_i` (prose `b_i = q_i c_i/λ_i` in the relief variable `r_i = t_i/2^350`). -/
def bCoef (q : Rat) (i : Nat) : Rat := q*power 700*baselineFactor i/baselineLambda i
def RowPoly.b0 (R : RowPoly) : Rat := bCoef R.q0 0
def RowPoly.b1 (R : RowPoly) : Rat := bCoef R.q1 1
def RowPoly.b2 (R : RowPoly) : Rat := bCoef R.q2 2
/-- `K = c + ν(b0 + 2 b1) + 3ν kw`. -/
def RowPoly.K (R : RowPoly) : Rat := R.c+nu*(R.b0+2*R.b1)+3*nu*R.kw
/-- `Cq = q3·2^1212` (`t3² = 2^1212 η²` at `t3 = 1/T`). -/
def RowPoly.Cq (R : RowPoly) : Rat := R.q3*power 1212
def loB (b : Rat) : Rat := min b (b*(1-1/power 60))
def hiB (b : Rat) : Rat := max b (b*(1-1/power 60))
def RowPoly.bLo (R : RowPoly) : Rat := loB R.b0+loB R.b1+loB R.b2+min 0 (-(R.kw*(256/1000000)))
def RowPoly.bHi (R : RowPoly) : Rat := hiB R.b0+hiB R.b1+hiB R.b2+max 0 (-(R.kw*(256/1000000)))
def etaMax : Rat := nu/64
def RowPoly.mLo (R : RowPoly) : Rat := R.K/etaMax+R.bLo+min 0 R.Cq*etaMax
def RowPoly.mHi (R : RowPoly) : Rat := -R.K/etaMax-R.bHi-max 0 R.Cq*etaMax

/-- **G2c** (Lemma 5 in Lean variables), lower alternative. -/
def RowLowerStatement : Prop :=
  ∀ (R : RowPoly) (T : Nat) (t0 t1 t2 Wv : Rat), 1≤T → BaselineOK T 0 t0 → BaselineOK T 1 t1 →
    BaselineOK T 2 t2 → WWindow T Wv → 0≤R.K → 0<R.mLo → eta T*R.mLo≤R.eval t0 t1 t2 (1/(T:Rat)) Wv

/-- The margin `μ = 2^-1997` of the design notes (6.1). -/
def muC : Rat := 1/power 1997

/-- Kernel-decidable certificate: either the `η·m` branch with `m ≥ 2^-1391`, or a pure `t3²` row with
`q3 ≥ μ`. Either gives `row ≥ μ/T²` on the box (`rowCert_sound`). -/
def rowCertOK (R : RowPoly) : Bool :=
  (decide (0≤R.K) && decide (1/power 1391≤R.mLo)) ||
  (decide (R.c=0) && decide (R.q0=0) && decide (R.q1=0) && decide (R.q2=0) && decide (R.kw=0) &&
    decide (muC≤R.q3))

end ConvexUnfolding.SectionI.PropW
