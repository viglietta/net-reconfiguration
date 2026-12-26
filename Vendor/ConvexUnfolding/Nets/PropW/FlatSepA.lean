module

public import ConvexUnfolding.Nets.PropW.FlatSepB


/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, item G1: the flat layouts are non-overlapping (assembly A)

Kernel checks (`decide +kernel`) of `ConvexUnfolding.Nets.PropW.FlatCheck` on the generated tables `ConvexUnfolding.Nets.PropW.FlatData`:
all checks of assembly A (the template table `templ_ok` is in `ConvexUnfolding.Nets.PropW.FlatSepB`);
**`flatA_disjoint`**: the 1,750 faces of assembly A (512 upper, 1,236 reflected lower, F0, F1) in the
flat layout are pairwise interior-disjoint.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.FlatSep

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatData
open ConvexUnfolding.TriangleSemantics

def faceA' (i : Nat) : Tri3 := FastTable.lk2 (0,0,0) faceAT i

theorem faceA'_eq_lk (i : Nat) : faceA' i = lk (0,0,0) faceA i := by
  unfold faceA' lk; rw [faceAT_eq, FastTable.lk2_ofChunks]
def infoA' (i : Nat) : Nat × Nat := lk (0,0) infoA i
def gfA' (i : Nat) : GF := lk (0,0,0,0,0) gfA i
def memA' (g t : Nat) : Nat := (memA.getD (g-1) []).getD t 0

def chA0 : List Nat := List.range' 0 250
def chA1 : List Nat := List.range' 250 250
def chA2 : List Nat := List.range' 500 250
def chA3 : List Nat := List.range' 750 250
def chA4 : List Nat := List.range' 1000 250
def chA5 : List Nat := List.range' 1250 250
def chA6 : List Nat := List.range' 1500 250
def fsA : List Nat := chA0 ++ chA1 ++ chA2 ++ chA3 ++ chA4 ++ chA5 ++ chA6

theorem hfsA : ∀ f, f<nA → f ∈ fsA := by
  intro f hf
  have : f<1750 := hf
  simp only [fsA, chA0, chA1, chA2, chA3, chA4, chA5, chA6, List.mem_append, List.mem_range'_1]
  omega

theorem oA0 : orientOK chA0 pt faceA'=true := by decide +kernel
theorem oA1 : orientOK chA1 pt faceA'=true := by decide +kernel
theorem oA2 : orientOK chA2 pt faceA'=true := by decide +kernel
theorem oA3 : orientOK chA3 pt faceA'=true := by decide +kernel
theorem oA4 : orientOK chA4 pt faceA'=true := by decide +kernel
theorem oA5 : orientOK chA5 pt faceA'=true := by decide +kernel
theorem oA6 : orientOK chA6 pt faceA'=true := by decide +kernel
theorem oA : orientOK fsA pt faceA'=true := by
  simp only [fsA, orientOK, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨oA0, oA1⟩, oA2⟩, oA3⟩, oA4⟩, oA5⟩, oA6⟩

theorem pA0 : plinesOK chA0 pt faceA' infoA' plA=true := by decide +kernel
theorem pA1 : plinesOK chA1 pt faceA' infoA' plA=true := by decide +kernel
theorem pA2 : plinesOK chA2 pt faceA' infoA' plA=true := by decide +kernel
theorem pA3 : plinesOK chA3 pt faceA' infoA' plA=true := by decide +kernel
theorem pA4 : plinesOK chA4 pt faceA' infoA' plA=true := by decide +kernel
theorem pA5 : plinesOK chA5 pt faceA' infoA' plA=true := by decide +kernel
theorem pA6 : plinesOK chA6 pt faceA' infoA' plA=true := by decide +kernel
theorem pA : plinesOK fsA pt faceA' infoA' plA=true := by
  simp only [fsA, plinesOK, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨pA0, pA1⟩, pA2⟩, pA3⟩, pA4⟩, pA5⟩, pA6⟩

theorem cA0 : clinesOK chA0 pt faceA' infoA' clA=true := by decide +kernel
theorem cA1 : clinesOK chA1 pt faceA' infoA' clA=true := by decide +kernel
theorem cA2 : clinesOK chA2 pt faceA' infoA' clA=true := by decide +kernel
theorem cA3 : clinesOK chA3 pt faceA' infoA' clA=true := by decide +kernel
theorem cA4 : clinesOK chA4 pt faceA' infoA' clA=true := by decide +kernel
theorem cA5 : clinesOK chA5 pt faceA' infoA' clA=true := by decide +kernel
theorem cA6 : clinesOK chA6 pt faceA' infoA' clA=true := by decide +kernel
theorem cA : clinesOK fsA pt faceA' infoA' clA=true := by
  simp only [fsA, clinesOK, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨cA0, cA1⟩, cA2⟩, cA3⟩, cA4⟩, cA5⟩, cA6⟩

theorem fA0 : coverFaces chA0 infoA' pcsA=true := by decide +kernel
theorem fA1 : coverFaces chA1 infoA' pcsA=true := by decide +kernel
theorem fA2 : coverFaces chA2 infoA' pcsA=true := by decide +kernel
theorem fA3 : coverFaces chA3 infoA' pcsA=true := by decide +kernel
theorem fA4 : coverFaces chA4 infoA' pcsA=true := by decide +kernel
theorem fA5 : coverFaces chA5 infoA' pcsA=true := by decide +kernel
theorem fA6 : coverFaces chA6 infoA' pcsA=true := by decide +kernel
theorem fA : coverFaces fsA infoA' pcsA=true := by
  simp only [fsA, coverFaces, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨fA0, fA1⟩, fA2⟩, fA3⟩, fA4⟩, fA5⟩, fA6⟩

theorem gA0 : groupOK chA0 137 pt faceA' infoA' gfA' gsA memA' tden tpt tface=true := by decide +kernel
theorem gA1 : groupOK chA1 137 pt faceA' infoA' gfA' gsA memA' tden tpt tface=true := by decide +kernel
theorem gA2 : groupOK chA2 137 pt faceA' infoA' gfA' gsA memA' tden tpt tface=true := by decide +kernel
theorem gA3 : groupOK chA3 137 pt faceA' infoA' gfA' gsA memA' tden tpt tface=true := by decide +kernel
theorem gA4 : groupOK chA4 137 pt faceA' infoA' gfA' gsA memA' tden tpt tface=true := by decide +kernel
theorem gA5 : groupOK chA5 137 pt faceA' infoA' gfA' gsA memA' tden tpt tface=true := by decide +kernel
theorem gA6 : groupOK chA6 137 pt faceA' infoA' gfA' gsA memA' tden tpt tface=true := by decide +kernel
theorem gA : groupOK fsA 137 pt faceA' infoA' gfA' gsA memA' tden tpt tface=true := by
  simp only [fsA, groupOK, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨gA0, gA1⟩, gA2⟩, gA3⟩, gA4⟩, gA5⟩, gA6⟩

theorem dA0 : directOK chA0 nA pt faceA' infoA' gfA'=true := by decide +kernel
theorem dA1 : directOK chA1 nA pt faceA' infoA' gfA'=true := by decide +kernel
theorem dA2 : directOK chA2 nA pt faceA' infoA' gfA'=true := by decide +kernel
theorem dA3 : directOK chA3 nA pt faceA' infoA' gfA'=true := by decide +kernel
theorem dA4 : directOK chA4 nA pt faceA' infoA' gfA'=true := by decide +kernel
theorem dA5 : directOK chA5 nA pt faceA' infoA' gfA'=true := by decide +kernel
theorem dA6 : directOK chA6 nA pt faceA' infoA' gfA'=true := by decide +kernel
theorem dA : directOK fsA nA pt faceA' infoA' gfA'=true := by
  simp only [fsA, directOK, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨dA0, dA1⟩, dA2⟩, dA3⟩, dA4⟩, dA5⟩, dA6⟩

theorem zA : linesNZ plA clA=true := by decide +kernel
theorem vA : coverOK plA clA pcsA=true := by decide +kernel
theorem kA : keysOK gsA=true := by decide +kernel

/-- **Assembly A is non-overlapping in the flat layout.** -/
theorem flatA_disjoint : ∀ i j, i<nA → j<nA → i≠j →
    InteriorsDisjoint (triOf pt (faceA' i)) (triOf pt (faceA' j)) :=
  flat_disjoint nA 137 pt faceA' infoA' plA clA pcsA gfA' gsA memA' tden tden_pos tpt tface tc
    fsA hfsA oA pA cA zA fA vA gA kA templ_ok dA

end ConvexUnfolding.SectionI.PropW.FlatSep
