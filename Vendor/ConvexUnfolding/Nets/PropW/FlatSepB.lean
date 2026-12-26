module

public import ConvexUnfolding.Nets.PropW.FlatData
public import ConvexUnfolding.Nets.PropW.FlatDataT

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, item G1: the flat layouts are non-overlapping (template table; assembly B)

Kernel checks (`decide +kernel`) of `ConvexUnfolding.Nets.PropW.FlatCheck` on the generated tables `ConvexUnfolding.Nets.PropW.FlatData`:
the template table (`templ_ok`, 9,316 pairs, shared by both assemblies) and all checks of
assembly B; **`flatB_disjoint`**: the 49 source-free faces of assembly B in the flat layout are
pairwise interior-disjoint.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.FlatSep

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatData
open ConvexUnfolding.TriangleSemantics

def pt (i : Nat) : IPt := FastTable.lk2 (0,0) vxyT i

theorem pt_eq_lk (i : Nat) : pt i = lk (0,0) vxy i := by
  unfold pt lk; rw [vxyT_eq, FastTable.lk2_ofChunks]
def tpt (i : Nat) : IPt := lk (0,0) tptT i
def tface (i : Nat) : Tri3 := lk (0,0,0) tfaceT i
def tc (i j : Nat) : TCert :=
  let c := (tcertRows.getD i 0/16^j)%16
  (c/8, (c/2)%4, c%2==1)

def faceB' (i : Nat) : Tri3 := lk (0,0,0) faceB i
def infoB' (i : Nat) : Nat × Nat := lk (0,0) infoB i
def gfB' (i : Nat) : GF := lk (0,0,0,0,0) gfB i
def memB' (g t : Nat) : Nat := (memB.getD (g-1) []).getD t 0

theorem tden_pos : 0<tden := by decide

theorem templ_ok : templOK 137 tpt tface tc=true := by decide +kernel

def fsB : List Nat := List.range nB
theorem hfsB : ∀ f, f<nB → f ∈ fsB := fun _ hf => List.mem_range.mpr hf

theorem oB : orientOK fsB pt faceB'=true := by decide +kernel
theorem pB : plinesOK fsB pt faceB' infoB' plB=true := by decide +kernel
theorem cB : clinesOK fsB pt faceB' infoB' clB=true := by decide +kernel
theorem zB : linesNZ plB clB=true := by decide +kernel
theorem fB : coverFaces fsB infoB' pcsB=true := by decide +kernel
theorem vB : coverOK plB clB pcsB=true := by decide +kernel
theorem gB : groupOK fsB 137 pt faceB' infoB' gfB' gsB memB' tden tpt tface=true := by decide +kernel
theorem kB : keysOK gsB=true := by decide +kernel
theorem dB : directOK fsB nB pt faceB' infoB' gfB'=true := by decide +kernel

/-- **Assembly B is non-overlapping in the flat layout.** -/
theorem flatB_disjoint : ∀ i j, i<nB → j<nB → i≠j →
    InteriorsDisjoint (triOf pt (faceB' i)) (triOf pt (faceB' j)) :=
  flat_disjoint nB 137 pt faceB' infoB' plB clB pcsB gfB' gsB memB' tden tden_pos tpt tface tc
    fsB hfsB oB pB cB zB fB vB gB kB templ_ok dB

end ConvexUnfolding.SectionI.PropW.FlatSep
