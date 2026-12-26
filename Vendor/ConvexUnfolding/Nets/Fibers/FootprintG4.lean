module

public import ConvexUnfolding.Nets.FixedSupport.CertTable
public import ConvexUnfolding.Nets.Exterior.ExteriorMesh

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Footprint constants of AMB Lemma 4.4, checked by the kernel

Data (all inherited, none new): the footprint `x, y` of every fixed vertex label from the certificate table `Cert.vtab` (`x = X/glob.dx`; bound to the actual inherited geometry by
`Cert.macro_ok`/`births_ok` through `FacetRel`), the 1,797 source-free faces
`ExteriorMesh.extFaces0` (upper faces: the first 561), and the active guards
`FixedGuardData.guards` 0, 1, 2 (cells 1, 5, 10; corners `(0,3,4)`, `(1,5,4)`, `(9,8,2)`;
helpers `vertexStart .. vertexStart+67`).

For root `X_c` (`c = 0, 1, 2`, own guard `guards[c]`) the **candidates** are the helpers of the
own guard that share an upper guard face with `X_c` (the possible parents `y` of `X_c`, AMB
Lemma 4.3). `D_c = O − X_c`, `O = (1/2, δ(1+δ)/(1+2δ))` the circumcentre of the roots. Proved by
`decide +kernel` (`g4_ok`) and unpacked (`g4_spec`): for every candidate `y`, with `e = p_y − X_c`,

* `e·D_c > 1/32` (`c = 0, 1`), `e·D_2 > 1/16` (`c = 2`);
* `e·(p_z − X_c) > 1/64` for every helper `z` of the own guard;
* `|e_y| < 1`, i.e. `−1 < e_y < 1`;

and there are exactly 7, 7, 16 candidates; also `X_0 = (0,0)`, `X_1 = (1,0)`, `X_2 = (1/2, 1/2+δ)`
in the table. These are the inputs `eD`, `ey` of `Scores.lemma44_root`, `Loads.lemma44_root_lean`,
`Scores.lemma44_x2` and `Scores.lemma45`, and the helper sign condition of Lemma 4.4.
They do not depend on the input (`N`, `T`, `L`, `H`), so they hold at `H̄`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.G4

open ConvexUnfolding.SectionH.FixedSupport ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionC

/-- The zero record (default of the table lookup). -/
def zrec : VRec := ⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,⟨0,0⟩,0⟩

/-- Footprint point of a fixed vertex label. -/
def pt (v : Nat) : Rat × Rat :=
  (((vtab.getD v zrec).x.val : Rat)/(glob.dx : Rat), ((vtab.getD v zrec).y.val : Rat)/(glob.dx : Rat))

/-- `δ = 2^-120`. -/
def delta : Rat := 1/(2:Rat)^120
/-- The circumcentre of the three roots. -/
def O : Rat × Rat := (1/2, delta*(1+delta)/(1+2*delta))

/-- The active guard of root `c`. -/
def guardOf (c : Nat) : FixedGuardData.GuardSpec := FixedGuardData.guards.getD c FixedGuardData.guard0

def isHelper (g : FixedGuardData.GuardSpec) (v : Nat) : Bool :=
  decide (g.vertexStart ≤ v) && decide (v < g.vertexStart + 68)

def inG (g : FixedGuardData.GuardSpec) (v : Nat) : Bool :=
  v == g.corners.1 || v == g.corners.2.1 || v == g.corners.2.2 || isHelper g v

/-- Helpers of the own guard sharing an upper guard face with `X_c`. -/
def candidates (c : Nat) : List Nat :=
  let g := guardOf c
  (((ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh.extFaces0.take 561).filter (fun f =>
      inG g f.1 && inG g f.2.1 && inG g f.2.2 && (f.1 == c || f.2.1 == c || f.2.2 == c))).flatMap
    (fun f => [f.1, f.2.1, f.2.2])).filter (isHelper g)

def dot (a b : Rat × Rat) : Rat := a.1*b.1 + a.2*b.2
def sub (a b : Rat × Rat) : Rat × Rat := (a.1 - b.1, a.2 - b.2)

/-- Helper points of guard `c`. -/
def helperPts (c : Nat) : List (Rat × Rat) :=
  (List.range 68).map (fun k => pt ((guardOf c).vertexStart + k))

/-- The threshold `1/32` (roots `X_0`, `X_1`) or `1/16` (root `X_2`). -/
def mu (c : Nat) : Rat := if c = 2 then 1/16 else 1/32

/-- One candidate passes the three G4 conditions. -/
def candOK (c y : Nat) : Bool :=
  let X := pt c
  let e := sub (pt y) X
  decide (mu c < dot e (sub O X)) &&
    (helperPts c).all (fun pz => decide ((1:Rat)/64 < dot e (sub pz X))) &&
    decide (-1 < e.2) && decide (e.2 < 1)

def g4ok : Bool :=
  decide (pt 0 = (0,0)) && decide (pt 1 = (1,0)) && decide (pt 2 = (1/2, 1/2 + delta)) &&
  decide ((candidates 0).eraseDups.length = 7) && decide ((candidates 1).eraseDups.length = 7) &&
  decide ((candidates 2).eraseDups.length = 16) &&
  (candidates 0).all (candOK 0) && (candidates 1).all (candOK 1) && (candidates 2).all (candOK 2)

theorem g4_ok : g4ok = true := by decide +kernel

/-- **G4, unpacked.** For `c ∈ {0,1,2}` and every candidate parent `y` of `X_c`, with `e = p_y − X_c`:
`e·D_c > mu c`, `e·(p_z − X_c) > 1/64` for every own-guard helper `z`, and `−1 < e_y < 1`. -/
theorem g4_spec (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (y : Nat) (hy : y ∈ candidates c) :
    mu c < dot (sub (pt y) (pt c)) (sub O (pt c)) ∧
    (∀ k, k < 68 → (1:Rat)/64 < dot (sub (pt y) (pt c)) (sub (pt ((guardOf c).vertexStart + k)) (pt c))) ∧
    -1 < (sub (pt y) (pt c)).2 ∧ (sub (pt y) (pt c)).2 < 1 := by
  have h := g4_ok
  unfold g4ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, h0⟩, h1⟩, h2⟩ := h
  have hy' : candOK c y = true := by
    rcases hc with rfl | rfl | rfl
    · exact List.all_eq_true.mp h0 y hy
    · exact List.all_eq_true.mp h1 y hy
    · exact List.all_eq_true.mp h2 y hy
  unfold candOK at hy'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy'
  obtain ⟨⟨⟨ha, hb⟩, hc1⟩, hc2⟩ := hy'
  refine ⟨ha, ?_, hc1, hc2⟩
  intro k hk
  have hm : pt ((guardOf c).vertexStart + k) ∈ helperPts c :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  have := List.all_eq_true.mp hb _ hm
  simpa using this

end ConvexUnfolding.SectionI.Fib.G4
