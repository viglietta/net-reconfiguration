module

public import ConvexUnfolding.Nets.PropW.Robust

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, item G1: the hierarchical flat-layout checker and its soundness

A literal flat layout is given by integer corner coordinates `pt : Nat → ℤ²` (the true layout scaled
by a positive constant), faces `face : Nat → ℕ³`, and the hierarchy `info f = (piece, coarse cell)`.
The Boolean checks below, run once by the kernel on the generated tables (`ConvexUnfolding.Nets.PropW.FlatData`), certify
that the layout is pairwise interior-disjoint without any per-pair table for the 1.5 million pairs:

* `orientOK`: every face positively oriented;
* `plinesOK` / `clinesOK`: every piece line (resp. coarse-cell line) has the faces of its first
  piece (cell) on its closed negative side and those of the second on its closed positive side;
* `coverOK`: every present pair of pieces / of cells of one piece has a line;
* `groupOK`, `keysOK`: every face of a guard cell is the affine image `D·P = L_g t + D·b_g` of the
  corners of template face `ti` of its group `g = (piece, cell)` (with a member table making the
  template face determine the layout face);
* `templOK`: ONE table of 9,316 template pairs, each with an edge-axis weak separation;
* `directOK`: the few same-cell pairs outside guard cells, by an edge-axis search.

Main theorem **`flat_disjoint`**: these checks imply `InteriorsDisjoint` of every two distinct faces.
The template separations are transported to every guard cell by `side_affine`-type algebra
(`transport_side`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalDevelopmentCertificate

abbrev IPt := Int × Int
abbrev Tri3 := Nat × Nat × Nat

def isd (E o p : IPt) : Int := E.1*(p.2-o.2)-E.2*(p.1-o.1)

def toQ (p : IPt) : Point Rat := ((p.1 : Rat), (p.2 : Rat))

theorem side_toQ (E o p : IPt) : side (toQ E) (toQ o) (toQ p)=((isd E o p : Int) : Rat) := by
  unfold side det sub toQ isd
  simp only [Rat.intCast_mul, Rat.intCast_sub]

/-- Two-level lookup (chunks of 64). -/
def lk {α : Type} (d : α) (t : List (List α)) (i : Nat) : α := (t.getD (i/64) []).getD (i%64) d

def triOf (pt : Nat → IPt) (f : Tri3) : Triangle Rat := ⟨toQ (pt f.1), toQ (pt f.2.1), toQ (pt f.2.2)⟩

def allLe (E o : IPt) (pt : Nat → IPt) (f : Tri3) : Bool :=
  decide (isd E o (pt f.1) ≤ 0) && decide (isd E o (pt f.2.1) ≤ 0) && decide (isd E o (pt f.2.2) ≤ 0)

def allGe (E o : IPt) (pt : Nat → IPt) (f : Tri3) : Bool :=
  decide (0 ≤ isd E o (pt f.1)) && decide (0 ≤ isd E o (pt f.2.1)) && decide (0 ≤ isd E o (pt f.2.2))

def iorient (pt : Nat → IPt) (f : Tri3) : Int :=
  isd ((pt f.2.1).1-(pt f.1).1, (pt f.2.1).2-(pt f.1).2) (pt f.1) (pt f.2.2)

theorem nondeg_of (pt : Nat → IPt) (f : Tri3) (h : 0<iorient pt f) : Nondegenerate (triOf pt f) := by
  unfold Nondegenerate triOf
  rw [orient_eq_det]
  have e : det (sub (toQ (pt f.2.1)) (toQ (pt f.1))) (sub (toQ (pt f.2.2)) (toQ (pt f.1)))=
      ((iorient pt f : Int) : Rat) := by
    unfold iorient det sub toQ isd; simp only [Rat.intCast_mul, Rat.intCast_sub]
  rw [e]
  intro h0
  have : (iorient pt f)=0 := by exact_mod_cast h0
  omega

theorem toQ_ne (E : IPt) (h : E≠(0,0)) : toQ E≠(0,0) := by
  intro h'
  apply h
  have h1 : ((E.1 : Int) : Rat)=0 := congrArg Prod.fst h'
  have h2 : ((E.2 : Int) : Rat)=0 := congrArg Prod.snd h'
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- Integer line separation gives interior disjointness. -/
theorem disjoint_of_line (pt : Nat → IPt) (E o : IPt) (f g : Tri3) (hE : E≠(0,0))
    (hf : allLe E o pt f=true) (hg : allGe E o pt g=true)
    (nf : 0<iorient pt f) (ng : 0<iorient pt g) :
    InteriorsDisjoint (triOf pt f) (triOf pt g) := by
  simp only [allLe, allGe, Bool.and_eq_true, decide_eq_true_eq] at hf hg
  apply separated_disjoint (toQ E) (toQ o) _ _ (toQ_ne E hE) (nondeg_of pt f nf) (nondeg_of pt g ng)
  all_goals
    first
    | (show side (toQ E) (toQ o) (toQ _) ≤ 0; rw [side_toQ]; exact_mod_cast (by omega))
    | (show 0 ≤ side (toQ E) (toQ o) (toQ _); rw [side_toQ]; exact_mod_cast (by omega))

theorem disjoint_symm {K : Type} [Field K] [LE K] [LT K] (s t : Triangle K)
    (h : InteriorsDisjoint s t) : InteriorsDisjoint t s := fun p ⟨a, b⟩ => h p ⟨b, a⟩

/-! ### Edge-axis search (for small residual pair lists) -/

def edgeLine (pt : Nat → IPt) (f : Tri3) (k : Nat) : IPt × IPt :=
  let a := if k=0 then pt f.1 else if k=1 then pt f.2.1 else pt f.2.2
  let b := if k=0 then pt f.2.1 else if k=1 then pt f.2.2 else pt f.1
  ((b.1-a.1, b.2-a.2), a)

def lineSep (E o : IPt) (pt : Nat → IPt) (f g : Tri3) : Bool :=
  decide (E≠(0,0)) && ((allLe E o pt f && allGe E o pt g) || (allGe E o pt f && allLe E o pt g))

def axisSep (pt : Nat → IPt) (f g : Tri3) : Bool :=
  [0,1,2].any (fun k => lineSep (edgeLine pt f k).1 (edgeLine pt f k).2 pt f g ||
    lineSep (edgeLine pt g k).1 (edgeLine pt g k).2 pt f g)

theorem disjoint_of_lineSep (pt : Nat → IPt) (E o : IPt) (f g : Tri3) (h : lineSep E o pt f g=true)
    (nf : 0<iorient pt f) (ng : 0<iorient pt g) : InteriorsDisjoint (triOf pt f) (triOf pt g) := by
  simp only [lineSep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hE, h | h⟩ := h
  · exact disjoint_of_line pt E o f g hE h.1 h.2 nf ng
  · exact disjoint_symm _ _ (disjoint_of_line pt E o g f hE h.2 h.1 ng nf)

theorem disjoint_of_axisSep (pt : Nat → IPt) (f g : Tri3) (h : axisSep pt f g=true)
    (nf : 0<iorient pt f) (ng : 0<iorient pt g) : InteriorsDisjoint (triOf pt f) (triOf pt g) := by
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
  rw [Bool.or_eq_true] at hk
  rcases hk with hk | hk <;> exact disjoint_of_lineSep pt _ _ f g hk nf ng

/-! ### Affine transport of template separations -/

def Lmap (u v t : IPt) : IPt := (t.1*u.1+t.2*v.1, t.1*u.2+t.2*v.2)

def idet (u v : IPt) : Int := u.1*v.2-u.2*v.1

/-- `D·P = L t + D·b`. -/
def cornerEq (D : Int) (u v b P t : IPt) : Bool :=
  decide (D*P.1=(Lmap u v t).1+D*b.1) && decide (D*P.2=(Lmap u v t).2+D*b.2)

/-- The transported Rat line: direction `L E`, base point `(L o + D b)/D`. -/
def tline (D : Int) (u v b E o : IPt) : Point Rat × Point Rat :=
  (toQ (Lmap u v E), ((((Lmap u v o).1+D*b.1 : Int) : Rat)/(D : Rat), (((Lmap u v o).2+D*b.2 : Int) : Rat)/(D : Rat)))

theorem mul_div_self' (D x : Rat) (hD : D≠0) : D*(x/D)=x := by
  rw [Rat.div_def]
  have : D*(x*D⁻¹)=x*(D*D⁻¹) := by grind
  rw [this, Rat.mul_inv_cancel _ hD, Rat.mul_one]

/-- `D · side = det(u,v) · template side` (`D > 0`). -/
theorem transport_side (D : Int) (hD : 0<D) (u v b E o P t : IPt) (h : cornerEq D u v b P t=true) :
    (D : Rat)*side (tline D u v b E o).1 (tline D u v b E o).2 (toQ P)=
      ((idet u v*isd E o t : Int) : Rat) := by
  simp only [cornerEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hDq : (D : Rat)≠0 := by
    intro h0; have : D=0 := by exact_mod_cast h0
    omega
  have q1 : (D : Rat)*(P.1 : Rat)=(((Lmap u v t).1+D*b.1 : Int) : Rat) := by
    rw [← h1]; simp only [Rat.intCast_mul]
  have q2 : (D : Rat)*(P.2 : Rat)=(((Lmap u v t).2+D*b.2 : Int) : Rat) := by
    rw [← h2]; simp only [Rat.intCast_mul]
  have r1 := mul_div_self' (D : Rat) ((((Lmap u v o).1+D*b.1 : Int) : Rat)) hDq
  have r2 := mul_div_self' (D : Rat) ((((Lmap u v o).2+D*b.2 : Int) : Rat)) hDq
  unfold tline side det sub toQ
  simp only []
  have e : (D : Rat)*(((Lmap u v E).1 : Int)*((P.2 : Rat)-(((Lmap u v o).2+D*b.2 : Int) : Rat)/(D : Rat))-
      ((Lmap u v E).2 : Int)*((P.1 : Rat)-(((Lmap u v o).1+D*b.1 : Int) : Rat)/(D : Rat)))=
      ((Lmap u v E).1 : Int)*((D : Rat)*(P.2 : Rat)-(D : Rat)*((((Lmap u v o).2+D*b.2 : Int) : Rat)/(D : Rat)))-
      ((Lmap u v E).2 : Int)*((D : Rat)*(P.1 : Rat)-(D : Rat)*((((Lmap u v o).1+D*b.1 : Int) : Rat)/(D : Rat))) := by
    grind
  rw [e, q1, q2, r1, r2]
  have ei : ((Lmap u v E).1)*(((Lmap u v t).2+D*b.2)-((Lmap u v o).2+D*b.2))-
      ((Lmap u v E).2)*(((Lmap u v t).1+D*b.1)-((Lmap u v o).1+D*b.1))=idet u v*isd E o t := by
    unfold Lmap idet isd; grind
  rw [← ei]
  simp only [Rat.intCast_mul, Rat.intCast_sub, Rat.intCast_add]

/-- `L E ≠ 0` when `det(u,v) ≠ 0` and `E ≠ 0`. -/
theorem Lmap_ne (u v E : IPt) (hd : idet u v≠0) (hE : E≠(0,0)) : Lmap u v E≠(0,0) := by
  intro h
  have h1 : E.1*u.1+E.2*v.1=0 := congrArg Prod.fst h
  have h2 : E.1*u.2+E.2*v.2=0 := congrArg Prod.snd h
  apply hE
  have a1 : idet u v*E.1=0 := by unfold idet; grind
  have a2 : idet u v*E.2=0 := by unfold idet; grind
  rcases Int.mul_eq_zero.mp a1 with h | h
  · exact absurd h hd
  rcases Int.mul_eq_zero.mp a2 with h' | h'
  · exact absurd h' hd
  exact Prod.ext h h'

theorem tline_ne (D : Int) (u v b E o : IPt) (hd : idet u v≠0) (hE : E≠(0,0)) :
    (tline D u v b E o).1≠(0,0) := toQ_ne _ (Lmap_ne u v E hd hE)

/-! ### The checks -/

abbrev PLine := Nat × Nat × IPt × IPt
abbrev CLine := Nat × Nat × Nat × IPt × IPt
abbrev Grp := IPt × IPt × IPt × (Nat × Nat)
abbrev GF := Nat × Nat × Nat × Nat × Nat
abbrev TCert := Nat × Nat × Bool

def orientOK (fs : List Nat) (pt : Nat → IPt) (face : Nat → Tri3) : Bool :=
  fs.all fun f => decide (0<iorient pt (face f))

def plineFor (pl : List PLine) (p q : Nat) : Option PLine := pl.find? (fun l => l.1==p && l.2.1==q)

def clineFor (cl : List CLine) (p c d : Nat) : Option CLine :=
  cl.find? (fun l => l.1==p && l.2.1==c && l.2.2.1==d)

def linesNZ (pl : List PLine) (cl : List CLine) : Bool :=
  pl.all (fun l => decide (l.2.2.1≠(0,0))) && cl.all (fun l => decide (l.2.2.2.1≠(0,0)))

def plinesOK (fs : List Nat) (pt : Nat → IPt) (face : Nat → Tri3) (info : Nat → Nat × Nat) (pl : List PLine) : Bool :=
  fs.all fun f => pl.all fun l =>
    (!((info f).1==l.1) || allLe l.2.2.1 l.2.2.2 pt (face f)) &&
    (!((info f).1==l.2.1) || allGe l.2.2.1 l.2.2.2 pt (face f))

def clinesOK (fs : List Nat) (pt : Nat → IPt) (face : Nat → Tri3) (info : Nat → Nat × Nat) (cl : List CLine) : Bool :=
  fs.all fun f => cl.all fun l =>
    (!(info f==(l.1, l.2.1)) || allLe l.2.2.2.1 l.2.2.2.2 pt (face f)) &&
    (!(info f==(l.1, l.2.2.1)) || allGe l.2.2.2.1 l.2.2.2.2 pt (face f))

def coverFaces (fs : List Nat) (info : Nat → Nat × Nat) (pcs : List (Nat × Nat)) : Bool :=
  fs.all (fun f => pcs.contains (info f))

def coverOK (pl : List PLine) (cl : List CLine) (pcs : List (Nat × Nat)) : Bool :=
  pcs.all fun x => pcs.all fun y => (!(decide (x.1<y.1)) || (plineFor pl x.1 y.1).isSome) &&
    (!(x.1==y.1 && decide (x.2<y.2)) || (clineFor cl x.1 x.2 y.2).isSome)

def dflt : Grp := ((0,0),(0,0),(0,0),(0,0))

def grpOf (gs : List Grp) (g : Nat) : Grp := gs.getD (g-1) dflt

def inTri (j : Nat) (t : Tri3) : Bool := j==t.1 || j==t.2.1 || j==t.2.2

def groupOK (fs : List Nat) (nt : Nat) (pt : Nat → IPt) (face : Nat → Tri3) (info : Nat → Nat × Nat) (gf : Nat → GF)
    (gs : List Grp) (member : Nat → Nat → Nat) (D : Int) (tpt : Nat → IPt) (tface : Nat → Tri3) : Bool :=
  fs.all fun f =>
    (gf f).1==0 ||
    (decide ((gf f).1 ≤ gs.length) && (grpOf gs (gf f).1).2.2.2==info f &&
      member (gf f).1 (gf f).2.1==f && decide ((gf f).2.1<nt) &&
      decide (idet (grpOf gs (gf f).1).1 (grpOf gs (gf f).1).2.1≠0) &&
      inTri (gf f).2.2.1 (tface (gf f).2.1) && inTri (gf f).2.2.2.1 (tface (gf f).2.1) &&
      inTri (gf f).2.2.2.2 (tface (gf f).2.1) &&
      cornerEq D (grpOf gs (gf f).1).1 (grpOf gs (gf f).1).2.1 (grpOf gs (gf f).1).2.2.1
        (pt (face f).1) (tpt (gf f).2.2.1) &&
      cornerEq D (grpOf gs (gf f).1).1 (grpOf gs (gf f).1).2.1 (grpOf gs (gf f).1).2.2.1
        (pt (face f).2.1) (tpt (gf f).2.2.2.1) &&
      cornerEq D (grpOf gs (gf f).1).1 (grpOf gs (gf f).1).2.1 (grpOf gs (gf f).1).2.2.1
        (pt (face f).2.2) (tpt (gf f).2.2.2.2))

def keysOK (gs : List Grp) : Bool :=
  (List.range gs.length).all fun a => (List.range gs.length).all fun b =>
    !((gs.getD a dflt).2.2.2==(gs.getD b dflt).2.2.2) || a==b

def tsepOK (tpt : Nat → IPt) (tface : Nat → Tri3) (tc : Nat → Nat → TCert) (i j : Nat) : Bool :=
  let L := edgeLine tpt (if (tc i j).1=0 then tface i else tface j) (tc i j).2.1
  decide (L.1≠(0,0)) && (if (tc i j).2.2 then allLe L.1 L.2 tpt (tface i) && allGe L.1 L.2 tpt (tface j)
    else allGe L.1 L.2 tpt (tface i) && allLe L.1 L.2 tpt (tface j))

def templOK (nt : Nat) (tpt : Nat → IPt) (tface : Nat → Tri3) (tc : Nat → Nat → TCert) : Bool :=
  (List.range nt).all fun i => (List.range nt).all fun j => !(decide (i<j)) || tsepOK tpt tface tc i j

def directOK (fs : List Nat) (n : Nat) (pt : Nat → IPt) (face : Nat → Tri3) (info : Nat → Nat × Nat) (gf : Nat → GF) : Bool :=
  fs.all fun a => !((gf a).1==0) ||
    (List.range n).all fun j => j==a || !(info j==info a) || axisSep pt (face a) (face j)

/-! ### Soundness -/

section Sound

variable (n nt : Nat) (pt : Nat → IPt) (face : Nat → Tri3) (info : Nat → Nat × Nat)

theorem allLe_corner (E o : IPt) (f : Tri3) (h : allLe E o pt f=true) (j : Nat) (hj : inTri j f=true) :
    isd E o (pt j) ≤ 0 := by
  simp only [allLe, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [inTri, Bool.or_eq_true, beq_iff_eq] at hj
  rcases hj with (rfl | rfl) | rfl <;> omega

theorem allGe_corner (E o : IPt) (f : Tri3) (h : allGe E o pt f=true) (j : Nat) (hj : inTri j f=true) :
    0 ≤ isd E o (pt j) := by
  simp only [allGe, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [inTri, Bool.or_eq_true, beq_iff_eq] at hj
  rcases hj with (rfl | rfl) | rfl <;> omega

theorem piece_pair (fs : List Nat) (hfs : ∀ f, f<n → f ∈ fs) (pl : List PLine) (cl : List CLine)
    (hpl : plinesOK fs pt face info pl=true) (hnz : linesNZ pl cl=true) (l : PLine) (hl : l ∈ pl)
    (i j : Nat) (hi : i<n) (hj : j<n) (hpi : (info i).1=l.1) (hpj : (info j).1=l.2.1)
    (ni : 0<iorient pt (face i)) (nj : 0<iorient pt (face j)) :
    InteriorsDisjoint (triOf pt (face i)) (triOf pt (face j)) := by
  have hE : l.2.2.1≠(0,0) := by
    simp only [linesNZ, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnz
    exact hnz.1 l hl
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hpl i (hfs i hi)) l hl
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hpl j (hfs j hj)) l hl
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1 h2
  rcases h1.1 with h | h1
  · exact absurd hpi h
  rcases h2.2 with h | h2
  · exact absurd hpj h
  exact disjoint_of_line pt _ _ _ _ hE h1 h2 ni nj

theorem cell_pair (fs : List Nat) (hfs : ∀ f, f<n → f ∈ fs) (pl : List PLine) (cl : List CLine)
    (hcl : clinesOK fs pt face info cl=true) (hnz : linesNZ pl cl=true) (l : CLine) (hl : l ∈ cl)
    (i j : Nat) (hi : i<n) (hj : j<n) (hpi : info i=(l.1, l.2.1)) (hpj : info j=(l.1, l.2.2.1))
    (ni : 0<iorient pt (face i)) (nj : 0<iorient pt (face j)) :
    InteriorsDisjoint (triOf pt (face i)) (triOf pt (face j)) := by
  have hE : l.2.2.2.1≠(0,0) := by
    simp only [linesNZ, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnz
    exact hnz.2 l hl
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcl i (hfs i hi)) l hl
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hcl j (hfs j hj)) l hl
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1 h2
  rcases h1.1 with h | h1
  · exact absurd hpi h
  rcases h2.2 with h | h2
  · exact absurd hpj h
  exact disjoint_of_line pt _ _ _ _ hE h1 h2 ni nj

theorem rat_le_of (D : Int) (hD : 0<D) (x : Rat) (z : Int) (h : (D : Rat)*x=(z : Rat)) (hz : z ≤ 0) :
    x ≤ 0 := by
  have hDq : (0 : Rat)<(D : Rat) := by exact_mod_cast hD
  have hzq : (z : Rat) ≤ 0 := by exact_mod_cast hz
  by_cases hx : x ≤ 0
  · exact hx
  · have hx' : 0<x := by grind
    have := Rat.mul_pos hDq hx'
    grind

theorem rat_ge_of (D : Int) (hD : 0<D) (x : Rat) (z : Int) (h : (D : Rat)*x=(z : Rat)) (hz : 0 ≤ z) :
    0 ≤ x := by
  have h' : (D : Rat)*(-x)=((-z : Int) : Rat) := by rw [Rat.intCast_neg, ← h]; grind
  have := rat_le_of D hD (-x) (-z) h' (by omega)
  grind

/-- Signs of the transported template line at the corners of a group face. -/
theorem group_face_sides (D : Int) (hD : 0<D) (u v b E o : IPt) (P : IPt) (t : IPt)
    (hc : cornerEq D u v b P t=true) (x : Int) (hx : isd E o t=x) :
    (D : Rat)*side (tline D u v b E o).1 (tline D u v b E o).2 (toQ P)=((idet u v*x : Int) : Rat) := by
  rw [← hx]; exact transport_side D hD u v b E o P t hc

theorem mul_sign_le (a x : Int) (ha : 0 ≤ a) (hx : x ≤ 0) : a*x ≤ 0 := by
  have := Int.mul_le_mul_of_nonneg_left hx ha; simpa using this

theorem mul_sign_ge (a x : Int) (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ a*x := Int.mul_nonneg ha hx

theorem mul_sign_le' (a x : Int) (ha : a ≤ 0) (hx : 0 ≤ x) : a*x ≤ 0 := by
  have := mul_sign_ge (-a) x (by omega) hx
  rw [Int.neg_mul] at this; omega

theorem mul_sign_ge' (a x : Int) (ha : a ≤ 0) (hx : x ≤ 0) : 0 ≤ a*x := by
  have := mul_sign_le (-a) x (by omega) hx
  rw [Int.neg_mul] at this; omega

end Sound

/-- The group (template) case of the main theorem. -/
theorem group_pair (n nt : Nat) (fs : List Nat) (hfs : ∀ f, f<n → f ∈ fs) (pt : Nat → IPt)
    (face : Nat → Tri3) (info : Nat → Nat × Nat)
    (gf : Nat → GF) (gs : List Grp) (member : Nat → Nat → Nat) (D : Int) (hD : 0<D)
    (tpt : Nat → IPt) (tface : Nat → Tri3) (tc : Nat → Nat → TCert)
    (hg : groupOK fs nt pt face info gf gs member D tpt tface=true) (ht : templOK nt tpt tface tc=true)
    (i j : Nat) (hi : i<n) (hj : j<n) (hgi : (gf i).1≠0) (hgg : (gf i).1=(gf j).1)
    (hlt : (gf i).2.1<(gf j).2.1)
    (ni : 0<iorient pt (face i)) (nj : 0<iorient pt (face j)) :
    InteriorsDisjoint (triOf pt (face i)) (triOf pt (face j)) := by
  have Gi := List.all_eq_true.mp hg i (hfs i hi)
  have Gj := List.all_eq_true.mp hg j (hfs j hj)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at Gi Gj
  rcases Gi with h0 | Gi
  · exact absurd h0 hgi
  rcases Gj with h0 | Gj
  · exact absurd (hgg ▸ h0) hgi
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hti⟩, hdet⟩, ia⟩, ib⟩, ic⟩, ca⟩, cb⟩, cc⟩ := Gi
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, htj⟩, _⟩, ja⟩, jb⟩, jc⟩, da⟩, db⟩, dc⟩ := Gj
  rw [← hgg] at da db dc
  have T := List.all_eq_true.mp ht _ (List.mem_range.mpr hti)
  have T2 := List.all_eq_true.mp T _ (List.mem_range.mpr htj)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at T2
  rcases T2 with h0 | T2
  · exact absurd hlt h0
  unfold tsepOK at T2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at T2
  obtain ⟨hE, T2⟩ := T2
  -- the template line and the transported Rat line
  generalize hL : edgeLine tpt (if (tc (gf i).2.1 (gf j).2.1).1=0 then tface (gf i).2.1 else tface (gf j).2.1)
    (tc (gf i).2.1 (gf j).2.1).2.1=L at hE T2
  generalize hu : (grpOf gs (gf i).1).1=u at hdet ca cb cc da db dc
  generalize hv : (grpOf gs (gf i).1).2.1=v at hdet ca cb cc da db dc
  generalize hb : (grpOf gs (gf i).1).2.2.1=b at ca cb cc da db dc
  have hne := tline_ne D u v b L.1 L.2 hdet hE
  -- corner identities
  have si : ∀ (P : IPt) (t : Nat), cornerEq D u v b P (tpt t)=true →
      (D : Rat)*side (tline D u v b L.1 L.2).1 (tline D u v b L.1 L.2).2 (toQ P)=
        ((idet u v*isd L.1 L.2 (tpt t) : Int) : Rat) :=
    fun P t hc => group_face_sides D hD u v b L.1 L.2 P (tpt t) hc _ rfl
  have nI := nondeg_of pt _ ni
  have nJ := nondeg_of pt _ nj
  unfold triOf at nI nJ ⊢
  by_cases hsg : (tc (gf i).2.1 (gf j).2.1).2.2=true
  · simp only [hsg, ↓reduceIte, Bool.and_eq_true] at T2
    obtain ⟨Ti, Tj⟩ := T2
    have xi := fun t (h : inTri t (tface (gf i).2.1)=true) => allLe_corner tpt L.1 L.2 _ Ti t h
    have xj := fun t (h : inTri t (tface (gf j).2.1)=true) => allGe_corner tpt L.1 L.2 _ Tj t h
    by_cases hdp : 0 ≤ idet u v
    · apply separated_disjoint _ _ _ _ hne nI nJ
      · exact rat_le_of D hD _ _ (si _ _ ca) (mul_sign_le _ _ hdp (xi _ ia))
      · exact rat_le_of D hD _ _ (si _ _ cb) (mul_sign_le _ _ hdp (xi _ ib))
      · exact rat_le_of D hD _ _ (si _ _ cc) (mul_sign_le _ _ hdp (xi _ ic))
      · exact rat_ge_of D hD _ _ (si _ _ da) (mul_sign_ge _ _ hdp (xj _ ja))
      · exact rat_ge_of D hD _ _ (si _ _ db) (mul_sign_ge _ _ hdp (xj _ jb))
      · exact rat_ge_of D hD _ _ (si _ _ dc) (mul_sign_ge _ _ hdp (xj _ jc))
    · have hdn : idet u v ≤ 0 := by omega
      apply disjoint_symm
      apply separated_disjoint _ _ _ _ hne nJ nI
      · exact rat_le_of D hD _ _ (si _ _ da) (mul_sign_le' _ _ hdn (xj _ ja))
      · exact rat_le_of D hD _ _ (si _ _ db) (mul_sign_le' _ _ hdn (xj _ jb))
      · exact rat_le_of D hD _ _ (si _ _ dc) (mul_sign_le' _ _ hdn (xj _ jc))
      · exact rat_ge_of D hD _ _ (si _ _ ca) (mul_sign_ge' _ _ hdn (xi _ ia))
      · exact rat_ge_of D hD _ _ (si _ _ cb) (mul_sign_ge' _ _ hdn (xi _ ib))
      · exact rat_ge_of D hD _ _ (si _ _ cc) (mul_sign_ge' _ _ hdn (xi _ ic))
  · simp only [hsg, ↓reduceIte, Bool.and_eq_true, Bool.false_eq_true] at T2
    obtain ⟨Ti, Tj⟩ := T2
    have xi := fun t (h : inTri t (tface (gf i).2.1)=true) => allGe_corner tpt L.1 L.2 _ Ti t h
    have xj := fun t (h : inTri t (tface (gf j).2.1)=true) => allLe_corner tpt L.1 L.2 _ Tj t h
    by_cases hdp : 0 ≤ idet u v
    · apply disjoint_symm
      apply separated_disjoint _ _ _ _ hne nJ nI
      · exact rat_le_of D hD _ _ (si _ _ da) (mul_sign_le _ _ hdp (xj _ ja))
      · exact rat_le_of D hD _ _ (si _ _ db) (mul_sign_le _ _ hdp (xj _ jb))
      · exact rat_le_of D hD _ _ (si _ _ dc) (mul_sign_le _ _ hdp (xj _ jc))
      · exact rat_ge_of D hD _ _ (si _ _ ca) (mul_sign_ge _ _ hdp (xi _ ia))
      · exact rat_ge_of D hD _ _ (si _ _ cb) (mul_sign_ge _ _ hdp (xi _ ib))
      · exact rat_ge_of D hD _ _ (si _ _ cc) (mul_sign_ge _ _ hdp (xi _ ic))
    · have hdn : idet u v ≤ 0 := by omega
      apply separated_disjoint _ _ _ _ hne nI nJ
      · exact rat_le_of D hD _ _ (si _ _ ca) (mul_sign_le' _ _ hdn (xi _ ia))
      · exact rat_le_of D hD _ _ (si _ _ cb) (mul_sign_le' _ _ hdn (xi _ ib))
      · exact rat_le_of D hD _ _ (si _ _ cc) (mul_sign_le' _ _ hdn (xi _ ic))
      · exact rat_ge_of D hD _ _ (si _ _ da) (mul_sign_ge' _ _ hdn (xj _ ja))
      · exact rat_ge_of D hD _ _ (si _ _ db) (mul_sign_ge' _ _ hdn (xj _ jb))
      · exact rat_ge_of D hD _ _ (si _ _ dc) (mul_sign_ge' _ _ hdn (xj _ jc))


/-- **The flat layout is pairwise interior-disjoint**, from the hierarchical checks. -/
theorem flat_disjoint (n nt : Nat) (pt : Nat → IPt) (face : Nat → Tri3) (info : Nat → Nat × Nat)
    (pl : List PLine) (cl : List CLine) (pcs : List (Nat × Nat)) (gf : Nat → GF) (gs : List Grp)
    (member : Nat → Nat → Nat) (D : Int) (hD : 0<D) (tpt : Nat → IPt) (tface : Nat → Tri3)
    (tc : Nat → Nat → TCert) (fs : List Nat) (hfs : ∀ f, f<n → f ∈ fs)
    (ho : orientOK fs pt face=true) (hp : plinesOK fs pt face info pl=true)
    (hc : clinesOK fs pt face info cl=true) (hnz : linesNZ pl cl=true)
    (hcf : coverFaces fs info pcs=true) (hv : coverOK pl cl pcs=true)
    (hg : groupOK fs nt pt face info gf gs member D tpt tface=true) (hk : keysOK gs=true)
    (ht : templOK nt tpt tface tc=true) (hd : directOK fs n pt face info gf=true) :
    ∀ i j, i<n → j<n → i≠j → InteriorsDisjoint (triOf pt (face i)) (triOf pt (face j)) := by
  have hon : ∀ f, f<n → 0<iorient pt (face f) := fun f hf => by
    have := List.all_eq_true.mp ho f (hfs f hf); simpa using this
  simp only [coverOK, List.all_eq_true] at hv
  have hpair := hv
  have hinfo : ∀ f, f<n → info f ∈ pcs := fun f hf => by
    have := List.all_eq_true.mp hcf f (hfs f hf); simpa using this
  -- the ordered cases
  have key : ∀ i j, i<n → j<n → i≠j →
      ((info i).1<(info j).1 ∨ ((info i).1=(info j).1 ∧ (info i).2<(info j).2) ∨
        (info i=info j ∧ ((gf i).1=0 ∨ ((gf i).1≠0 ∧ (gf j).1≠0 ∧ (gf i).2.1<(gf j).2.1)))) →
      InteriorsDisjoint (triOf pt (face i)) (triOf pt (face j)) := by
    intro i j hi hj hij hcase
    have Pij := hpair _ (hinfo i hi) _ (hinfo j hj)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Option.isSome_iff_exists, Bool.and_eq_false_imp, beq_iff_eq] at Pij
    rcases hcase with h1 | h2 | h3
    · rcases Pij.1 with h | ⟨l, hl⟩
      · exact absurd h1 h
      · have hm := List.mem_of_find?_eq_some hl
        have hq := List.find?_some hl
        simp only [Bool.and_eq_true, beq_iff_eq] at hq
        exact piece_pair n pt face info fs hfs pl cl hp hnz l hm i j hi hj hq.1.symm hq.2.symm (hon i hi) (hon j hj)
    · rcases Pij.2 with h | ⟨l, hl⟩
      · exact absurd h2.2 (h h2.1)
      · have hm := List.mem_of_find?_eq_some hl
        have hq := List.find?_some hl
        simp only [Bool.and_eq_true, beq_iff_eq] at hq
        apply cell_pair n pt face info fs hfs pl cl hc hnz l hm i j hi hj _ _ (hon i hi) (hon j hj)
        · exact Prod.ext hq.1.1.symm hq.1.2.symm
        · exact Prod.ext (h2.1.symm.trans hq.1.1.symm) hq.2.symm
    · obtain ⟨heq, h3⟩ := h3
      rcases h3 with h0 | ⟨hgi, hgj, hlt⟩
      · have Dd := List.all_eq_true.mp hd i (hfs i hi)
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.all_eq_true,
          List.mem_range, beq_iff_eq] at Dd
        rcases Dd with h | Dd
        · exact absurd h0 h
        rcases Dd j hj with (h | h) | h
        · exact absurd h.symm hij
        · exact absurd heq.symm h
        · exact disjoint_of_axisSep pt _ _ h (hon i hi) (hon j hj)
      · -- same group
        have Gi := List.all_eq_true.mp hg i (hfs i hi)
        have Gj := List.all_eq_true.mp hg j (hfs j hj)
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at Gi Gj
        rcases Gi with h | Gi
        · exact absurd h hgi
        rcases Gj with h | Gj
        · exact absurd h hgj
        have ki := Gi.1.1.1.1.1.1.1.1.1.2
        have li := Gi.1.1.1.1.1.1.1.1.1.1
        have kj := Gj.1.1.1.1.1.1.1.1.1.2
        have lj := Gj.1.1.1.1.1.1.1.1.1.1
        have hsame : (gf i).1=(gf j).1 := by
          have K := List.all_eq_true.mp hk ((gf i).1-1) (List.mem_range.mpr (by omega))
          have K2 := List.all_eq_true.mp K ((gf j).1-1) (List.mem_range.mpr (by omega))
          simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, beq_iff_eq] at K2
          rcases K2 with h | h
          · exfalso; apply h
            have e1 : (gs.getD ((gf i).1-1) dflt).2.2.2=info i := ki
            have e2 : (gs.getD ((gf j).1-1) dflt).2.2.2=info j := kj
            rw [e1, e2, heq]
          · omega
        exact group_pair n nt fs hfs pt face info gf gs member D hD tpt tface tc hg ht i j hi hj hgi hsame hlt
          (hon i hi) (hon j hj)
  intro i j hi hj hij
  by_cases hp1 : (info i).1=(info j).1
  · by_cases hp2 : (info i).2=(info j).2
    · have heq : info i=info j := Prod.ext hp1 hp2
      by_cases hgi : (gf i).1=0
      · exact key i j hi hj hij (Or.inr (Or.inr ⟨heq, Or.inl hgi⟩))
      by_cases hgj : (gf j).1=0
      · exact disjoint_symm _ _ (key j i hj hi (Ne.symm hij) (Or.inr (Or.inr ⟨heq.symm, Or.inl hgj⟩)))
      -- distinct template faces
      have Gi := List.all_eq_true.mp hg i (hfs i hi)
      have Gj := List.all_eq_true.mp hg j (hfs j hj)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at Gi Gj
      rcases Gi with h | Gi
      · exact absurd h hgi
      rcases Gj with h | Gj
      · exact absurd h hgj
      have mi := Gi.1.1.1.1.1.1.1.1.2
      have mj := Gj.1.1.1.1.1.1.1.1.2
      have ki := Gi.1.1.1.1.1.1.1.1.1.2
      have li := Gi.1.1.1.1.1.1.1.1.1.1
      have kj := Gj.1.1.1.1.1.1.1.1.1.2
      have lj := Gj.1.1.1.1.1.1.1.1.1.1
      have hsame : (gf i).1=(gf j).1 := by
        have K := List.all_eq_true.mp hk ((gf i).1-1) (List.mem_range.mpr (by omega))
        have K2 := List.all_eq_true.mp K ((gf j).1-1) (List.mem_range.mpr (by omega))
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, beq_iff_eq] at K2
        rcases K2 with h | h
        · exfalso; apply h
          have e1 : (gs.getD ((gf i).1-1) dflt).2.2.2=info i := ki
          have e2 : (gs.getD ((gf j).1-1) dflt).2.2.2=info j := kj
          rw [e1, e2, heq]
        · omega
      have hne : (gf i).2.1≠(gf j).2.1 := by
        intro h; apply hij; rw [← mi, ← mj, hsame, h]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact key i j hi hj hij (Or.inr (Or.inr ⟨heq, Or.inr ⟨hgi, hgj, h⟩⟩))
      · exact disjoint_symm _ _ (key j i hj hi (Ne.symm hij) (Or.inr (Or.inr ⟨heq.symm, Or.inr ⟨hgj, hgi, h⟩⟩)))
    · rcases Nat.lt_or_gt_of_ne hp2 with h | h
      · exact key i j hi hj hij (Or.inr (Or.inl ⟨hp1, h⟩))
      · exact disjoint_symm _ _ (key j i hj hi (Ne.symm hij) (Or.inr (Or.inl ⟨hp1.symm, h⟩)))
  · rcases Nat.lt_or_gt_of_ne hp1 with h | h
    · exact key i j hi hj hij (Or.inl h)
    · exact disjoint_symm _ _ (key j i hj hi (Ne.symm hij) (Or.inl h))

end ConvexUnfolding.SectionI.PropW
