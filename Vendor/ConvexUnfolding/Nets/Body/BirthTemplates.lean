module

public import ConvexUnfolding.Nets.Body.Template
public import ConvexUnfolding.Polyhedron.LiteralStellarHistory

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Templates of the literal stellar birth formulas

Module `ConvexUnfolding.Nets.Body.BirthTemplates`, namespace `ConvexUnfolding.SectionI.Con`.

Holes: `0..11` the twelve coordinates of the parent facet (`p0, p1, p2, normal`, each `x, y, z`),
`12` the constant relief, `13, 14, 15` the constant birth coefficients `b0, b1, b2`
(`facetHoles f b`). The templates `tArea`, `tScalar`, `tSide i`, `tApex` mirror
`LiteralStellarBirth.area`, `LiteralStellarScalar.scalar`, `side0/1/2`, `birthPoint` operation by
operation; `fill_*` prove (by `rfl`) that filling them gives exactly the inherited expressions, so that
every child coordinate of `LiteralStellarHistory.split` is a filled template (`split_fill`).
Budgets of the inversion nodes are in the symbolic `R` (see `ConvexUnfolding.Nets.Body.BirthInv`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.LiteralStellarScalar
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.StellarHistoryJet (Birth)

/-- Point templates. -/
structure T3 where
  x : Tmpl
  y : Tmpl
  z : Tmpl

def T3.sub (p q : T3) : T3 := ⟨p.x-q.x,p.y-q.y,p.z-q.z⟩
def T3.fill (h : Nat → Expr) (p : T3) : E3 := ⟨p.x.fill h,p.y.fill h,p.z.fill h⟩

def tP0 : T3 := ⟨.hole 0,.hole 1,.hole 2⟩
def tP1 : T3 := ⟨.hole 3,.hole 4,.hole 5⟩
def tP2 : T3 := ⟨.hole 6,.hole 7,.hole 8⟩
def tN : T3 := ⟨.hole 9,.hole 10,.hole 11⟩
def tRel : Tmpl := .hole 12
def tB : Nat → Tmpl
  | 0 => .hole 13
  | 1 => .hole 14
  | _ => .hole 15

/-- The hole assignment of a parent facet and a birth. -/
def facetHoles (f : EFacet) (b : Birth) : Nat → Expr
  | 0 => f.p0.x | 1 => f.p0.y | 2 => f.p0.z
  | 3 => f.p1.x | 4 => f.p1.y | 5 => f.p1.z
  | 6 => f.p2.x | 7 => f.p2.y | 8 => f.p2.z
  | 9 => f.normal.x | 10 => f.normal.y | 11 => f.normal.z
  | 12 => .const b.relief | 13 => .const b.b0 | 14 => .const b.b1 | 15 => .const b.b2
  | _ => .const 0

/-- `area`: one inversion (`normal.z`, budget `0·R+1`). -/
def tArea : Tmpl :=
  let e := tP1.sub tP0
  let g := tP2.sub tP0
  Tmpl.dv (e.x*g.y-e.y*g.x) tN.z 0 3

/-- Template side record. -/
structure TSide where
  D : Tmpl
  X : Tmpl
  T : Tmpl
  z : Tmpl
  Z : Tmpl
  slope : Tmpl
  normal : T3

def tEdgeQ (e : T3) : Tmpl := e.x*e.x+e.y*e.y+Tmpl.param*e.z*e.z
def tEdgeK (e n : T3) : Tmpl := e.y*n.x-e.x*n.y

/-- `scalar`, with budgets `D*D ↦ 2R+2`, `2*D ↦ R+2`, `4 ↦ 3`, `1+z ↦ 3`, `Z ↦ 3`. -/
def tScalar (b r A : Tmpl) (n e : T3) : TSide :=
  let u := Tmpl.param
  let q := tEdgeQ e
  let K := tEdgeK e n
  let D := b*A+r*u*K
  let X := Tmpl.dv (u*r*r*q*n.z*n.z) (D*D) 2 2
  let T := Tmpl.dv n.z (2*D) 1 2*(1-Tmpl.dv X 4 0 3)
  let mx := e.y*n.z-u*e.z*n.y
  let my := u*e.z*n.x-e.x*n.z
  let mz := e.x*n.y-e.y*n.x
  let z := q*u*r*r*T*T
  let Z := (1-z)*n.z+2*u*r*T*mz
  let nx := Tmpl.dv ((1-z)*n.x+2*r*T*mx) (1+z) 0 3
  let ny := Tmpl.dv ((1-z)*n.y+2*r*T*my) (1+z) 0 3
  let nz := Tmpl.dv Z (1+z) 0 3
  ⟨D,X,T,z,Z,Tmpl.dv (2*T*A) Z 0 3,⟨nx,ny,nz⟩⟩

def tSide : Nat → TSide
  | 0 => tScalar (tB 0) tRel tArea tN (tP2.sub tP1)
  | 1 => tScalar (tB 1) tRel tArea tN (tP0.sub tP2)
  | _ => tScalar (tB 2) tRel tArea tN (tP1.sub tP0)

def tInverseSlope (s : Tmpl) : Tmpl := Tmpl.dv 1 s 0 3
def tInverseSum (s0 s1 s2 : Tmpl) : Tmpl := ((0+tInverseSlope s0)+tInverseSlope s1)+tInverseSlope s2
def tWeight (s S : Tmpl) : Tmpl := Tmpl.dv (tInverseSlope s) S 0 3
def tCoordinate (l0 l1 l2 p0 p1 p2 : Tmpl) : Tmpl := ((0+l0*p0)+l1*p1)+l2*p2

def tApexOf (p0 p1 p2 : T3) (s0 s1 s2 : Tmpl) (R : Tmpl) : T3 :=
  let S := tInverseSum s0 s1 s2
  let l0 := tWeight s0 S
  let l1 := tWeight s1 S
  let l2 := tWeight s2 S
  ⟨tCoordinate l0 l1 l2 p0.x p1.x p2.x+0,
   tCoordinate l0 l1 l2 p0.y p1.y p2.y+0,
   tCoordinate l0 l1 l2 p0.z p1.z p2.z+Tmpl.dv R S 0 3⟩

def tApex : T3 := tApexOf tP0 tP1 tP2 (tSide 0).slope (tSide 1).slope (tSide 2).slope tRel

theorem fill_area (f : EFacet) (b : Birth) : tArea.fill (facetHoles f b)=area f := rfl

theorem fill_side0 (f : EFacet) (b : Birth) :
    (tSide 0).normal.fill (facetHoles f b)=(side0 f b).normal ∧
      (tSide 0).slope.fill (facetHoles f b)=(side0 f b).slope := ⟨rfl,rfl⟩

theorem fill_side1 (f : EFacet) (b : Birth) :
    (tSide 1).normal.fill (facetHoles f b)=(side1 f b).normal ∧
      (tSide 1).slope.fill (facetHoles f b)=(side1 f b).slope := ⟨rfl,rfl⟩

theorem fill_side2 (f : EFacet) (b : Birth) :
    (tSide 2).normal.fill (facetHoles f b)=(side2 f b).normal ∧
      (tSide 2).slope.fill (facetHoles f b)=(side2 f b).slope := ⟨rfl,rfl⟩

theorem fill_apex (f : EFacet) (b : Birth) : tApex.fill (facetHoles f b)=birthPoint f b := rfl

end ConvexUnfolding.SectionI.Con
