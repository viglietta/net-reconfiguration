module
public import ConvexUnfolding.Nets.TheoremT.MixedAxisAlgebra

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Crossing tests for the three fixed source boundary faces

A witness gives a literal exterior corner lying beyond exactly the stated side.
Each signed determinant has been checked over both source ordinate intervals.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.RationalTreeDevelopment

def boundaryWitnesses : List (Nat × Nat × Nat × Nat) := [
  (0,137,0,1),(0,281,2,1),(0,282,0,1),(0,283,2,1),(0,285,0,0),
  (0,286,0,1),(0,288,0,0),(0,295,0,0),(0,308,0,1),(0,309,0,1),
  (0,310,0,1),(0,311,0,1),(0,312,0,1),(0,313,0,1),(0,314,0,1),
  (0,315,0,1),(0,316,0,1),(0,317,0,1),(0,318,0,1),(0,319,0,1),
  (0,320,0,1),(0,321,0,1),(0,322,0,1),(1,143,0,0),(1,281,0,1),
  (1,282,1,2),(1,283,0,1),(1,288,1,2),(1,295,1,0),(1,308,1,1),
  (1,309,1,1),(1,310,1,1),(1,311,1,1),(1,312,1,1),(1,313,1,1),
  (1,314,1,1),(1,315,1,1),(1,316,1,1),(1,317,1,1),(1,318,1,1),
  (1,319,1,1),(1,320,1,1),(1,321,1,1),(1,322,1,1),(4,0,0,1),
  (4,1,0,1),(4,2,0,1),(4,3,0,1),(4,4,0,1),(4,5,0,1),
  (4,6,0,1),(4,7,0,1),(4,139,0,0),(4,140,0,1),(4,141,0,1),
  (4,144,0,1),(4,145,0,1),(4,146,0,1),(4,147,0,1),(4,148,0,1),
  (4,149,0,1),(4,150,0,1),(4,151,0,1)]

def boundaryCheck (r : Nat × Nat × Nat × Nat) : Bool :=
  let S := fun j => site (at3 (shape r.1) j)
  let w := extPt 6 (at3 (tabLabels r.2.1) r.2.2.2)
  decide (r.1<5) && decide (r.2.1<561) && decide (r.2.2.1<3) && decide (r.2.2.2<3) &&
    [0,1,2].all (fun j => positive (signLine (j != r.2.2.1)
      (testLine (S j) (S ((j+1)%3)) (S j) w)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem boundary_checked : boundaryWitnesses.all boundaryCheck=true := by decide +kernel

def hasBoundary (k f i : Nat) : Bool :=
  [0,1,2].any (fun j => boundaryWitnesses.contains (k,f,i,j))

def boundaryResidual (k f : Nat) : Bool :=
  if k=0 then [0,1,2,3,4,5,6,7,139,140].contains f
  else if k=1 then [140,141,144,145,146,147,148,149,150,151,285,286].contains f
  else if k=4 then [137,143,281,286].contains f
  else false

def boundaryCoverage (g : Nat) : Bool :=
  [0,1,4].all (fun k => !commonRoot (shape k) (tabLabels g) || hasBoundary k g 0 ||
    ((k<2) && hasBoundary k g (2-k) && hasBoundary (1-k) g 0) || boundaryResidual k g)

private theorem coverage_0 : (List.range' 0 64).all boundaryCoverage=true := by decide +kernel
private theorem coverage_64 : (List.range' 64 64).all boundaryCoverage=true := by decide +kernel
private theorem coverage_128 : (List.range' 128 64).all boundaryCoverage=true := by decide +kernel
private theorem coverage_192 : (List.range' 192 64).all boundaryCoverage=true := by decide +kernel
private theorem coverage_256 : (List.range' 256 64).all boundaryCoverage=true := by decide +kernel
private theorem coverage_320 : (List.range' 320 64).all boundaryCoverage=true := by decide +kernel
private theorem coverage_384 : (List.range' 384 64).all boundaryCoverage=true := by decide +kernel
private theorem coverage_448 : (List.range' 448 64).all boundaryCoverage=true := by decide +kernel
private theorem coverage_512 : (List.range' 512 49).all boundaryCoverage=true := by decide +kernel

theorem fixed_boundary_coverage (k g : Nat) (hk : k=0 ∨ k=1 ∨ k=4) (hg : g<561)
    (h : commonRoot (shape k) (tabLabels g)=true) :
    hasBoundary k g 0=true ∨ (k<2 ∧ hasBoundary k g (2-k)=true ∧ hasBoundary (1-k) g 0=true) ∨
      boundaryResidual k g=true := by
  have sub (i n : Nat) (C : (List.range' i n).all boundaryCoverage=true)
      (hi : i≤g) (hn : g<i+n) := List.all_eq_true.mp C g (List.mem_range'_1.mpr ⟨hi,hn⟩)
  have cg : boundaryCoverage g=true := by
    by_cases hh : g<64
    · exact sub _ _ coverage_0 (by omega) (by omega)
    by_cases hh : g<128
    · exact sub _ _ coverage_64 (by omega) (by omega)
    by_cases hh : g<192
    · exact sub _ _ coverage_128 (by omega) (by omega)
    by_cases hh : g<256
    · exact sub _ _ coverage_192 (by omega) (by omega)
    by_cases hh : g<320
    · exact sub _ _ coverage_256 (by omega) (by omega)
    by_cases hh : g<384
    · exact sub _ _ coverage_320 (by omega) (by omega)
    by_cases hh : g<448
    · exact sub _ _ coverage_384 (by omega) (by omega)
    by_cases hh : g<512
    · exact sub _ _ coverage_448 (by omega) (by omega)
    exact sub _ _ coverage_512 (by omega) (by omega)

  have km : k∈[0,1,4] := by simp; omega
  have ch := List.all_eq_true.mp cg k km
  simp only [h,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ch
  grind only

theorem boundary_signs (k f i j : Nat) (hr : (k,f,i,j)∈boundaryWitnesses) (u v : Rat)
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) :
    let A := fun n => point (site (at3 (shape k) n)) u v
    let w := point (extPt 6 (at3 (tabLabels f) j)) u v
    i<3 ∧ j<3 ∧ ∀ n, n<3 →
      if n=i then orient (A n) (A ((n+1)%3)) w<0 else 0<orient (A n) (A ((n+1)%3)) w := by
  intro A w
  have checked := List.all_eq_true.mp boundary_checked _ hr
  simp only [boundaryCheck,Bool.and_eq_true,decide_eq_true_eq] at checked
  refine ⟨checked.1.1.2,checked.1.2,?_⟩
  intro n hn
  have nm : n∈[0,1,2] := by simp; omega
  have h := comparison_positive _ _ _ _ _ (List.all_eq_true.mp checked.2 n nm) u v hu hv
  by_cases hni : n=i
  · simp only [hni,ite_true,bne_self_eq_false] at h ⊢
    change 0<(-1:Rat)*orient (A i) (A ((i+1)%3)) w at h
    grind
  · simp only [hni,ite_false,bne_iff_ne.mpr hni] at h ⊢
    change 0<(1:Rat)*orient (A n) (A ((n+1)%3)) w at h
    grind

#print axioms fixed_boundary_coverage
#print axioms boundary_signs
end ConvexUnfolding.SectionK.MixedFaces
