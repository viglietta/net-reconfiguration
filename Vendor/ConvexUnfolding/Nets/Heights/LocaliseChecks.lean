module

public import ConvexUnfolding.Nets.Heights.Response
public import ConvexUnfolding.Nets.Heights.Curvature
public import ConvexUnfolding.Nets.Heights.Nondegenerate
public import ConvexUnfolding.Nets.Heights.LocaliseData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Curvature localisation of the relief responses: the finite checks

Module `ConvexUnfolding.Nets.Heights.LocaliseChecks`,
namespace `ConvexUnfolding.SectionI.Ext`.

This module only defines Bool checkers over the generated data of `ConvexUnfolding.Nets.Heights.LocaliseData` and the
inherited `activeBirths`, footprint table `fpLook` and faces `extFaces0`, and proves by
`decide +kernel` that they return `true`. The meaning of the checks is used and proved in
`ConvexUnfolding.Nets.Heights.Localise`. Sets of labels are bit masks (`inM S v = S.testBit v`), so that the kernel uses
its accelerated `Nat` operations.

Checks (all `decide +kernel`):
* `skel_ok`: `birthSkel` is the label skeleton of `activeBirths`;
* `bary_ok`: for every active birth `(z,(p0,p1,p2),(β0,β1,β2))`, `β0+β1+β2 = 1`,
  `fpLook z = Σ βi fpLook pi` (both coordinates, exact rationals), and all four labels are `< 285`;
* `regions_ok`: for every birth `j`, its parents are not collinear in the footprint, `regTab j`
  is a valid chain from the parents (each listed birth `k ≥ j` has its parents already in the
  region), its mask is `regM j` and the mask of the listed vertices is `spM j`; likewise for the
  three sub-regions `subTab j m` (seeds `z_j` and two parents, births `k > j`) with masks `subM j m`;
* `supp_ok`: along the birth list, a birth outside `spM j` is not birth `j` and has no parent in
  `spM j` (so the response of relief `j` vanishes off `spM j`);
* `pairs_ok0 … pairs_ok6`: for every `j` and every star of `starTab`, every cyclic pair of faces
  `(a, b)` satisfies `pairM` (`b` misses the support, or `a` lies in the region, or `a` and `b` share
  two region labels outside the support), in both orders;
* `loc_ok0 … loc_ok6`: for every `j` and every star whose vertex is not `z_j` or a parent of `j`,
  the star misses the support of `j` or lies in one sub-region of `j`;
* `stars_nd`: every star face has labels `< 285` and positive footprint determinant;
* `upperLit_eq`: the generated list `upperLit` is `extFaces0.take 561`;
* `stars_cert`: every star face is an upper footprint face (`upperLit`) containing the
  star vertex, consecutive faces are counterclockwise neighbours around the vertex, and every upper
  face containing the vertex occurs in the star.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

/-! ## 1. Bit-mask sets and the pair checker -/

/-- Membership in a bit-mask set of labels. -/
def inM (S v : Nat) : Bool := S.testBit v

/-- The mask of the three corners of a face. -/
def fm (t : Nat × Nat × Nat) : Nat := 2^t.1 ||| 2^t.2.1 ||| 2^t.2.2

def allInM (t : Nat × Nat × Nat) (S : Nat) : Bool := fm t &&& S == fm t
def noneInM (t : Nat × Nat × Nat) (sp : Nat) : Bool := fm t &&& sp == 0

/-- `x ≠ y` are corners of `b`, both in the region `S` and outside the support `sp`. -/
def edgeM (S sp x y : Nat) (b : Nat × Nat × Nat) : Bool :=
  x != y && inM (fm b) x && inM (fm b) y && inM S x && inM S y && !inM sp x && !inM sp y

/-- The pair condition for consecutive faces `a`, `b` of a star. -/
def pairM (S sp : Nat) (a b : Nat × Nat × Nat) : Bool :=
  noneInM b sp || allInM a S || edgeM S sp a.1 a.2.1 b || edgeM S sp a.1 a.2.2 b || edgeM S sp a.2.1 a.2.2 b

/-- The pair condition on every cyclic pair of a star, in both orders. -/
def starM (S sp : Nat) (st : List (Nat × Nat × Nat)) : Bool :=
  (cycPairs st).all (fun p => pairM S sp p.1 p.2 && pairM S sp p.2 p.1)

/-! ## 2. Births -/

abbrev Skel := Nat × Nat × Nat × Nat

def skelOf (b : BirthRec) : Skel := (b.1, b.2.1.1, b.2.1.2.1, b.2.1.2.2)

/-- The skeleton entry of birth `k` (vertex, parents). -/
def bsk (k : Nat) : Skel := birthSkel.getD k (0,0,0,0)

theorem skel_ok : activeBirths.map skelOf=birthSkel := by decide +kernel

def baryOK (b : BirthRec) : Bool :=
  decide (b.2.2.1+b.2.2.2.1+b.2.2.2.2=1) &&
  decide (b.2.2.1*((fpLook b.2.1.1).1 : Rat)+b.2.2.2.1*((fpLook b.2.1.2.1).1 : Rat)+
    b.2.2.2.2*((fpLook b.2.1.2.2).1 : Rat)=((fpLook b.1).1 : Rat)) &&
  decide (b.2.2.1*((fpLook b.2.1.1).2 : Rat)+b.2.2.2.1*((fpLook b.2.1.2.1).2 : Rat)+
    b.2.2.2.2*((fpLook b.2.1.2.2).2 : Rat)=((fpLook b.1).2 : Rat)) &&
  decide (b.1<285) && decide (b.2.1.1<285) && decide (b.2.1.2.1<285) && decide (b.2.1.2.2<285)

theorem bary_ok : activeBirths.all baryOK=true := by decide +kernel

/-- A chain of births `K` from the mask `acc`: each birth `k ≥ lo`, `k < 136`, has its three
parents in the current mask, and its vertex is then added. -/
def chainOK (lo : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | acc, k::K => decide (k<136) && decide (lo≤k) && inM acc (bsk k).2.1 && inM acc (bsk k).2.2.1 &&
      inM acc (bsk k).2.2.2 && chainOK lo (acc ||| 2^(bsk k).1) K

/-- The mask reached by a chain. -/
def chainAcc : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, k::K => chainAcc (acc ||| 2^(bsk k).1) K

/-- Seeds of sub-region `m` of birth `j`: `z_j` and the parents other than parent `m`. -/
def subSeeds (j m : Nat) : Nat × Nat × Nat :=
  if m=0 then ((bsk j).1, (bsk j).2.2.1, (bsk j).2.2.2)
  else if m=1 then ((bsk j).1, (bsk j).2.1, (bsk j).2.2.2)
  else ((bsk j).1, (bsk j).2.1, (bsk j).2.2.1)

def parTri (j : Nat) : Nat × Nat × Nat := ((bsk j).2.1, (bsk j).2.2.1, (bsk j).2.2.2)

def triNd (t : Nat × Nat × Nat) : Bool := decide (ldet (fpLook t.1) (fpLook t.2.1) (fpLook t.2.2)≠0)

def regionOK (j : Nat) : Bool :=
  triNd (parTri j) && chainOK j (fm (parTri j)) (regTab.getD j []) &&
  decide (chainAcc (fm (parTri j)) (regTab.getD j [])=regM.getD j 0) &&
  decide (chainAcc 0 (regTab.getD j [])=spM.getD j 0)

def subOK (j m : Nat) : Bool :=
  triNd (subSeeds j m) && chainOK (j+1) (fm (subSeeds j m)) ((subTab.getD j []).getD m []) &&
  decide (chainAcc (fm (subSeeds j m)) ((subTab.getD j []).getD m [])=(subM.getD j []).getD m 0)

theorem regions_ok : (List.range 136).all (fun j => regionOK j && (List.range 3).all (subOK j))=true := by
  decide +kernel

/-- Along the skeleton (indices from `n`): a birth outside `sp` is not `j` and has no parent in `sp`. -/
def suppChk (j sp : Nat) : Nat → List Skel → Bool
  | _, [] => true
  | n, s::l => (inM sp s.1 || (n != j && !inM sp s.2.1 && !inM sp s.2.2.1 && !inM sp s.2.2.2)) && suppChk j sp (n+1) l

theorem supp_ok : (List.range 136).all (fun j => suppChk j (spM.getD j 0) 0 birthSkel)=true := by decide +kernel

/-! ## 3. Pair checks on the stars (chunks over `j`) -/

def pairsChk (a n : Nat) : Bool :=
  (List.range' a n).all (fun j => starTab.all (fun zs => starM (regM.getD j 0) (spM.getD j 0) zs.2))

theorem pairs_ok0 : pairsChk 0 20=true := by decide +kernel
theorem pairs_ok1 : pairsChk 20 20=true := by decide +kernel
theorem pairs_ok2 : pairsChk 40 20=true := by decide +kernel
theorem pairs_ok3 : pairsChk 60 20=true := by decide +kernel
theorem pairs_ok4 : pairsChk 80 20=true := by decide +kernel
theorem pairs_ok5 : pairsChk 100 20=true := by decide +kernel
theorem pairs_ok6 : pairsChk 120 16=true := by decide +kernel

/-! ## 4. Localisation checks -/

def locM (j z : Nat) (st : List (Nat × Nat × Nat)) : Bool :=
  z==(bsk j).1 || z==(bsk j).2.1 || z==(bsk j).2.2.1 || z==(bsk j).2.2.2 ||
  st.all (fun f => noneInM f (spM.getD j 0)) ||
  (List.range 3).any (fun m => st.all (fun f => allInM f ((subM.getD j []).getD m 0)))

def locChk (a n : Nat) : Bool := (List.range' a n).all (fun j => starTab.all (fun zs => locM j zs.1 zs.2))

theorem loc_ok0 : locChk 0 20=true := by decide +kernel
theorem loc_ok1 : locChk 20 20=true := by decide +kernel
theorem loc_ok2 : locChk 40 20=true := by decide +kernel
theorem loc_ok3 : locChk 60 20=true := by decide +kernel
theorem loc_ok4 : locChk 80 20=true := by decide +kernel
theorem loc_ok5 : locChk 100 20=true := by decide +kernel
theorem loc_ok6 : locChk 120 16=true := by decide +kernel

/-! ## 5. The star data -/

def faceNd (f : Nat × Nat × Nat) : Bool :=
  decide (f.1<285) && decide (f.2.1<285) && decide (f.2.2<285) &&
  decide (0<ldet (fpLook f.1) (fpLook f.2.1) (fpLook f.2.2))

theorem stars_nd : starTab.all (fun zs => zs.2.all faceNd)=true := by decide +kernel

/-- The two corners following `z` counterclockwise in the face `f`. -/
def nextOf (z : Nat) (f : Nat × Nat × Nat) : Nat × Nat :=
  if f.1=z then (f.2.1, f.2.2) else if f.2.1=z then (f.2.2, f.1) else (f.1, f.2.1)

theorem upperLit_eq : upperLit=extFaces0.take 561 := by decide +kernel

def upperFaces : List (Nat × Nat × Nat) := upperLit

def starCert (z : Nat) (st : List (Nat × Nat × Nat)) : Bool :=
  st.all (fun f => upperFaces.contains f && inM (fm f) z) &&
  (cycPairs st).all (fun p => (nextOf z p.1).2==(nextOf z p.2).1) &&
  upperFaces.all (fun f => !inM (fm f) z || st.contains f)

theorem stars_cert : starTab.all (fun zs => starCert zs.1 zs.2)=true := by decide +kernel

end ConvexUnfolding.SectionI.Ext
