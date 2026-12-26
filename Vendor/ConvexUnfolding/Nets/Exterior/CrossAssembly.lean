module

public import ConvexUnfolding.Nets.Exterior.ExtAcceptance
public import ConvexUnfolding.Nets.Body.Defs

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Test X1 (Python `cross_assembly_acceptance`) in Lean

A Lean transcription of the reference program
(`ExteriorLayout.__init__`, `nominal_values`, `cross_contacts`, `classify_pair`,
`intersection_vertices`, `segment_intersection`, `closed_triangle_contains`,
`classify_first_order`) and of the reference program (`cross_assembly_acceptance`), with the
helpers `gradient`, `bary`, `source_phases`,
`LightCap.S`, `propagate_component`
 and `fields_at`.

* `x1Of P Hh nu O N e`: X1 for the exterior mask `e` of the mesh with `N` sources, reference
  points `P v` and reference heights `Hh v` (vertex labels), unit curvature `nu` and
  circumcentre `O`.
* `x1 Hc x e`: X1 at the selected reliefs, i.e. on `Con.reference Hc x` (points and heights
  from `Con.refPoint`, `nu = 2^-600`, `O = Python macro.CIRCUMCENTER`). The Interface name
  `x1 (x e : W)` is `x1 coeffHeight` once HGT provides `coeffHeight`.

* the hinge list of `LightCap.E` for the retained edges is built directly as
  `(I0 x).1, (I0 x).2, reflected label` (the two faces of a retained label do not change under
  the reflection of a lower tree in its rim); the order is Python's `sorted(retained)`;
* the three trees of the layout (assemblies) are computed by `ufTreeParts` on the local face
  pairs, not on the reflected incidence (same pairs);
* Python's integer rescaling of coordinates (`integer_points`, `common_denominator`) multiplies
  every gap by a positive constant and is omitted.
Nothing here is evaluated by the kernel. No property of X1 is proved.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.Interface (W srcN)

/-! ### Planar rational vectors -/

abbrev Q2 := Rat × Rat

def add2 (a b : Q2) : Q2 := (a.1+b.1, a.2+b.2)
def sub2 (a b : Q2) : Q2 := (a.1-b.1, a.2-b.2)
def scale2 (c : Rat) (a : Q2) : Q2 := (c*a.1, c*a.2)
def dot2 (a b : Q2) : Rat := a.1*b.1+a.2*b.2
def det2 (a b : Q2) : Rat := a.1*b.2-a.2*b.1
/-- Python `J(a) = (-a[1], a[0])`. -/
def J2 (a : Q2) : Q2 := (-a.2, a.1)
/-- Python tuple order on points. -/
def ltQ2 (p q : Q2) : Bool := decide (p.1<q.1) || (decide (p.1=q.1) && decide (p.2<q.2))

def minL (l : List Rat) : Rat := l.foldl min (l.headD 0)
def maxL (l : List Rat) : Rat := l.foldl max (l.headD 0)
def minQ2 (l : List Q2) : Q2 := l.foldl (fun a b => if ltQ2 b a then b else a) (l.headD (0,0))
def maxQ2 (l : List Q2) : Q2 := l.foldl (fun a b => if ltQ2 a b then b else a) (l.headD (0,0))

/-! ### Python `gradient`, `bary`, `source_phases` -/

/-- Python `gradient(p, h, f)` for the face `(a, b, c)`. -/
def gradient (P : Nat → Q2) (H : Nat → Rat) (f : Tri) : Q2 :=
  let u := sub2 (P f.2.1) (P f.1)
  let v := sub2 (P f.2.2) (P f.1)
  let d := det2 u v
  let x := H f.2.1-H f.1
  let y := H f.2.2-H f.1
  ((x*v.2-y*u.2)/d, (u.1*y-v.1*x)/d)

/-- Python `bary(p, (0,1,2), z)`. -/
def bary (P : Nat → Q2) (z : Q2) : Rat × Rat × Rat :=
  let a := P 0
  let b := P 1
  let c := P 2
  let d := det2 (sub2 b a) (sub2 c a)
  (det2 (sub2 b z) (sub2 c z)/d, det2 (sub2 c z) (sub2 a z)/d, det2 (sub2 a z) (sub2 b z)/d)

def tri3 (t : Rat × Rat × Rat) (i : Nat) : Rat := if i=0 then t.1 else if i=1 then t.2.1 else t.2.2

/-- Python `source_phases(P, (s0, st, m0x, m0y, mtx, mty))`: `(omega_i, translation_i)`. -/
def sourcePhases (P : Nat → Q2) (s0 st m0x m0y mtx mty : Rat) : List (Rat × Q2) :=
  let lam0 := bary P (0,0)
  let lx := bary P (1,0)
  let ly := bary P (0,1)
  let ell := fun i => tri3 lam0 i*st+(tri3 lx i-tri3 lam0 i)*mtx+(tri3 ly i-tri3 lam0 i)*mty
  [(s0-ell 0, scale2 (-1) (J2 (sub2 (m0x, m0y) (scale2 (ell 0) (P 0))))),
   (ell 2, scale2 (-(ell 2)) (J2 (P 2))),
   (0, (0,0))]

/-! ### The decoded state used by the layout -/

def lowerList : List Nat := (List.range 1797).filter lowerV
def allList : List Nat := (List.range 1797).filter allV

/-- Python `state.lower_parts`. -/
def lowerParts (N : Nat) (e : List Bool) : List (List Nat) :=
  (ufTreeParts 1797 lowerList (selEdges N e lowerV)).getD []

/-- Python `state.lower_rims[i]`: the rim hinge whose lower face lies in the part. -/
def partRim (N : Nat) (part : List Nat) : Nat × Nat :=
  rimEdge (((List.range 6).find? (fun a => part.contains (lowerRim N a))).getD 0)

/-! ### Python `ExteriorLayout.__init__`: reflection of each lower tree in its rim -/

/-- Reflection of `p` in the line through `o` with direction `d`. -/
def reflectPt (o d p : Q2) : Q2 :=
  let dd := sub2 p o
  add2 o (sub2 (scale2 (2*dot2 dd d/dot2 d d) d) dd)

def triList (t : Tri) : List Nat := [t.1, t.2.1, t.2.2]

def mapTri (mp : List (Nat × Nat)) (t : Tri) : Tri :=
  ((mp.lookup t.1).getD t.1, (mp.lookup t.2.1).getD t.2.1, (mp.lookup t.2.2).getD t.2.2)

/-- Layout state: appended points with their origins, the layout faces (by local face index),
and the vertex maps of the lower trees (in part order). -/
abbrev LayoutState := List (Q2 × Nat) × List Tri × List (List (Nat × Nat))

def reflectPart (P : Nat → Q2) (nv : Nat) (orig : List Tri) (st : LayoutState)
    (pr : List Nat × (Nat × Nat)) : LayoutState :=
  let part := pr.1
  let a := pr.2.1
  let b := pr.2.2
  let o := P a
  let d := sub2 (P b) o
  let verts := ((part.flatMap (fun q => triList (orig.getD q (0,0,0)))).mergeSort
    (fun x y => decide (x≤y))).eraseDups
  let step := fun (acc : List (Q2 × Nat) × List (Nat × Nat)) (v : Nat) =>
    if (acc.2.lookup v).isSome then acc
    else (acc.1++[(reflectPt o d (P v), v)], acc.2++[(v, nv+acc.1.length)])
  let res := verts.foldl step (st.1, [(a,a),(b,b)])
  let faces := (List.range st.2.1.length).map (fun q =>
    if part.contains q then mapTri res.2 (orig.getD q (0,0,0)) else st.2.1.getD q (0,0,0))
  (res.1, faces, st.2.2++[res.2])

/-- The layout of the decoded state: appended points, layout faces, lower-tree vertex maps. -/
def layoutOf (P : Nat → Q2) (N : Nat) (e : List Bool) : LayoutState :=
  let parts := lowerParts N e
  (parts.zip (parts.map (partRim N))).foldl (reflectPart P (901+N) (extFaces N)) ([], extFaces N, [])

/-- Layout point and origin of a layout vertex index. -/
def lpt (P : Nat → Q2) (N : Nat) (L : LayoutState) (i : Nat) : Q2 :=
  if i<901+N then P i else (L.1.getD (i-(901+N)) ((0,0),0)).1
def lorig (N : Nat) (L : LayoutState) (i : Nat) : Nat :=
  if i<901+N then i else (L.1.getD (i-(901+N)) ((0,0),0)).2
def lface (L : LayoutState) (q : Nat) : Tri := L.2.1.getD q (0,0,0)

/-- Python `reflected_kept`, as `(f, g, label)` hinges sorted by label (Python
`sorted(self.retained)` and `LightCap.E`). -/
def selectedHinges (N : Nat) (e : List Bool) (L : LayoutState) : List (Nat × Nat × (Nat × Nat)) :=
  let parts := lowerParts N e
  let hs := ((List.range 2697).filter (fun x => bit e x && !isPortB (E0 x))).map (fun x =>
    let fg := I0 x
    let lab := shiftPair N (E0 x)
    if 561≤fg.1 ∧ 561≤fg.2 then
      let mp := L.2.2.getD (partIdx parts fg.1) []
      let a := (mp.lookup lab.1).getD lab.1
      let b := (mp.lookup lab.2).getD lab.2
      (fg.1, fg.2, (min a b, max a b))
    else (fg.1, fg.2, lab))
  hs.mergeSort (fun p q => lexLe p.2.2 q.2.2)

/-! ### Nominal first-order field (Python `nominal_values`, `propagate_component`, `fields_at`) -/

section Field
variable (P : Nat → Q2) (Hh : Nat → Rat) (N : Nat) (L : LayoutState)

def lP : Nat → Q2 := lpt P N L
def lH (i : Nat) : Rat := Hh (lorig N L i)
def capG (q : Nat) : Q2 := gradient (lP P N L) (lH Hh N L) (lface L q)
/-- Python `LightCap.S(f, p)`. -/
def capS (q : Nat) (p : Q2) : Q2 := scale2 (dot2 (capG P Hh N L q) p/2) (capG P Hh N L q)
/-- Python `fields_at(cap, fields, f, p)` for the field `(om, tr)`. -/
def fieldAt (q : Nat) (fld : Rat × Q2) (p : Q2) : Q2 := add2 (capS P Hh N L q p) (add2 fld.2 (scale2 fld.1 (J2 p)))

def adjOf (sel : List (Nat × Nat × (Nat × Nat))) (f : Nat) : List (Nat × Nat × Nat) :=
  sel.filterMap (fun h => if h.1=f then some (h.2.1, h.2.2.1, h.2.2.2)
    else if h.2.1=f then some (h.1, h.2.2.1, h.2.2.2) else none)

/-- One pop of Python's `propagate_component` stack. -/
def propStep (sel : List (Nat × Nat × (Nat × Nat))) (st : List (Option (Rat × Q2)) × List Nat) :
    List (Option (Rat × Q2)) × List Nat :=
  match st.2 with
  | [] => st
  | f::rest =>
    let fld := (st.1.getD f none).getD (0, (0,0))
    let uf := fieldAt P Hh N L f fld
    (adjOf sel f).foldl (fun acc gab =>
      let g := gab.1
      if (acc.1.getD g none).isSome then acc else
      let pa := lP P N L gab.2.1
      let pb := lP P N L gab.2.2
      let ed := sub2 pb pa
      let want := sub2 (sub2 (uf pb) (uf pa)) (capS P Hh N L g ed)
      let om2 := dot2 want (J2 ed)/dot2 ed ed
      let tr2 := sub2 (sub2 (uf pa) (capS P Hh N L g pa)) (scale2 om2 (J2 pa))
      (acc.1.set g (some (om2, tr2)), g::acc.2)) (st.1, rest)

def iterN {α : Type} (g : α → α) : Nat → α → α
  | 0, a => a
  | k+1, a => iterN g k (g a)

/-- Python `propagate_component(cap, selected, root)`. -/
def propagate (sel : List (Nat × Nat × (Nat × Nat))) (root : Nat) : List (Option (Rat × Q2)) :=
  (iterN (propStep P Hh N L sel) 1798
    (((List.replicate 1797 none).set root (some (0, (0,0)))), [root])).1

end Field

/-! ### Python `classify_pair` and `classify_first_order` -/

def closedContains (t : List Q2) (p : Q2) : Bool :=
  [0,1,2].all (fun i => decide (0≤det2 (sub2 (t.getD ((i+1)%3) (0,0)) (t.getD i (0,0))) (sub2 p (t.getD i (0,0)))))

def insideSeg (p x y : Q2) : Bool := decide (det2 (sub2 y x) (sub2 p x)=0) && decide (dot2 (sub2 p x) (sub2 p y)≤0)

def segInter (a b c d : Q2) : List Q2 :=
  let u := sub2 b a
  let v := sub2 d c
  let cr := det2 u v
  let w := sub2 c a
  if cr≠0 then
    let t := det2 w v/cr
    let s := det2 w u/cr
    if 0≤t ∧ t≤1 ∧ 0≤s ∧ s≤1 then [add2 a (scale2 t u)] else []
  else if det2 u w≠0 then []
  else [a,b,c,d].filter (fun p => insideSeg p a b && insideSeg p c d)

def interVerts (a b : List Q2) : List Q2 :=
  ((a.filter (closedContains b))++(b.filter (closedContains a))++
    ([0,1,2].flatMap (fun i => [0,1,2].flatMap (fun j =>
      segInter (a.getD i (0,0)) (a.getD ((i+1)%3) (0,0)) (b.getD j (0,0)) (b.getD ((j+1)%3) (0,0)))))).eraseDups

/-- A first-order contact row: corners in face `a` and face `b`, and the axis direction. -/
abbrev Row := Nat × Nat × Q2

inductive Contact where
  | disjoint
  | overlap
  | point (rows : List Row)
  | edge (rows : List Row)
  | unexpected

/-- Python `classify_pair` on the two layout triangles `aa`, `bb`. -/
def classifyPair (aa bb : List Q2) : Contact :=
  let boxGap := fun (c : Q2 → Rat) =>
    max (minL (bb.map c)-maxL (aa.map c)) (minL (aa.map c)-maxL (bb.map c))
  if 0<boxGap Prod.fst ∨ 0<boxGap Prod.snd then .disjoint else
  let cand := [aa, bb].flatMap (fun t => [0,1,2].flatMap (fun k => [(-1 : Rat), 1].map (fun sg =>
    let ed := sub2 (t.getD ((k+1)%3) (0,0)) (t.getD k (0,0))
    (scale2 sg ed, minL (aa.flatMap (fun x => bb.map (fun y => sg*det2 ed (sub2 y x))))))))
  if cand.any (fun c => decide (0<c.2)) then .disjoint else
  let axes := (cand.filter (fun c => decide (c.2=0))).map Prod.fst
  if axes.isEmpty then .overlap else
  let vs := interVerts aa bb
  let common := (aa.filter (fun p => bb.contains p)).eraseDups
  if vs.length=1 then
    let p := vs.headD (0,0)
    if common.contains p then .point (axes.map (fun q => (aa.idxOf p, bb.idxOf p, q))) else .unexpected
  else if 2≤vs.length then
    let p := minQ2 vs
    let r := maxQ2 vs
    if common.length=2 ∧ common.contains p ∧ common.contains r ∧ vs.all (fun z => decide (det2 (sub2 r p) (sub2 z p)=0)) then
      match axes.find? (fun q => decide (det2 q (sub2 r p)=0)) with
      | some q => .edge [(aa.idxOf p, bb.idxOf p, q), (aa.idxOf r, bb.idxOf r, q)]
      | none => .unexpected
    else .unexpected
  else .unexpected

/-- Python `classify_first_order(...) == 'accept'`; a zero row (`undecided_zero`, raised as
`ZeroContactRow`) and `UnexpectedContact` count as rejection. -/
def acceptFirstOrder (c : Contact) (val : Row → Rat) : Bool :=
  match c with
  | .disjoint => true
  | .overlap => false
  | .point rows => rows.all (fun r => val r≠0) && rows.any (fun r => decide (0<val r))
  | .edge rows => rows.all (fun r => val r≠0) && rows.all (fun r => decide (0<val r))
  | .unexpected => false

/-! ### Python `cross_assembly_acceptance` -/

/-- Unit curvature `nu = 2^-600` (Python `reference_family.NU`). -/
def nuC : Rat := 1/2^600
/-- `DELTA = 2^-120` (Python `construct_near_similarity_closure.DELTA`). -/
def deltaC : Rat := 1/2^120
/-- Python `macro.CIRCUMCENTER = (1/2, DELTA(1+DELTA)/(1+2 DELTA))`. -/
def circumC : Q2 := (1/2, deltaC*(1+deltaC)/(1+2*deltaC))

/-- **Test X1** for reference points `P`, reference heights `Hh` (by vertex label), unit
curvature `nu` and circumcentre `O`, on the mesh with `N` sources and exterior mask `e`. -/
def x1Of (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool) : Bool :=
  let L := layoutOf P N e
  let sel := selectedHinges N e L
  let lp := lP P N L
  let bridges := [0,1,2].map (fun c => (I0 (portIdx c)).1)
  let ph := sourcePhases lp nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)
  let comps := [0,1,2].map (fun i => propagate P Hh N L sel (bridges.getD i 0))
  let field := fun (q : Nat) => ([0,1,2].find? (fun i => ((comps.getD i []).getD q none).isSome)).map (fun i =>
    let fl := (((comps.getD i []).getD q none).getD (0,(0,0)))
    let phi := ph.getD i (0,(0,0))
    let root := bridges.getD i 0
    let off := sub2 phi.2 (capS P Hh N L root (lp i))
    (fl.1+phi.1, add2 fl.2 off))
  let value := fun (q k : Nat) => fieldAt P Hh N L q ((field q).getD (0,(0,0))) (lp ((triList (lface L q)).getD k 0))
  let parts := (ufTreeParts 1797 allList (selEdges N e allV)).getD []
  let inB := fun q => partIdx parts q==partIdx parts (bridges.getD 0 0)
  let tri := fun q => (triList (lface L q)).map lp
  -- Python assertions of `ExteriorLayout` and `nominal_values`
  parts.length==3 &&
  (partIdx parts (bridges.getD 0 0)!=partIdx parts (bridges.getD 1 0)) &&
  (partIdx parts (bridges.getD 0 0)!=partIdx parts (bridges.getD 2 0)) &&
  (partIdx parts (bridges.getD 1 0)!=partIdx parts (bridges.getD 2 0)) &&
  (List.range 1797).all (fun q => decide (0<det2 (sub2 ((tri q).getD 1 (0,0)) ((tri q).getD 0 (0,0)))
    (sub2 ((tri q).getD 2 (0,0)) ((tri q).getD 0 (0,0))))) &&
  (List.range 1797).all (fun q => (field q).isSome) &&
  sel.all (fun h => [h.2.2.1, h.2.2.2].all (fun v =>
    value h.1 ((triList (lface L h.1)).idxOf v)==value h.2.1 ((triList (lface L h.2.1)).idxOf v))) &&
  -- every cross-assembly pair (A face first) is accepted at first order
  (List.range 1797).all (fun f => inB f || (List.range 1797).all (fun g => !inB g ||
    acceptFirstOrder (classifyPair (tri f) (tri g))
      (fun r => det2 r.2.2 (sub2 (value g r.2.1) (value f r.1)))))

/-- **Test X1 at the selected reliefs**: on `Con.reference Hc x`, with `Hc` the coefficient
height. -/
def x1 (Hc : W → Nat) (x e : W) : Bool :=
  match ConvexUnfolding.SectionI.Con.reference Hc x with
  | some o => x1Of (fun v => ((ConvexUnfolding.SectionI.Con.refPoint o v).x, (ConvexUnfolding.SectionI.Con.refPoint o v).y))
      (fun v => (ConvexUnfolding.SectionI.Con.refPoint o v).z) nuC circumC (srcN x) e
  | none => false

end ConvexUnfolding.SectionI.Ext
