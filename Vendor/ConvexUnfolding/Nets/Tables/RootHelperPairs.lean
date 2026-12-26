module
public import ConvexUnfolding.Nets.Fibers.DiskFixed
public import ConvexUnfolding.Nets.Heights.Curvature
public import ConvexUnfolding.Nets.Tables.H1CurvatureData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Orientation of the actual stars in the three root guards

The signed field sum uses the gradient on the face to the right of a
directed edge followed by that on its left. A reflected guard reverses
these ordered pairs. Rotation of the cyclic starting point has no effect.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootHelpers
open ConvexUnfolding.SectionC.FixedGuardData (guardVertex)
open ConvexUnfolding.SectionI.Ext (cycPairs)
open ConvexUnfolding.SectionI.Fib.DF (nbF lfE)
open ConvexUnfolding.SectionI.H1Cert (guardSpec guardOff)
open ConvexUnfolding.SectionJ.Registered

def gramCycle (G : Nat → SectionI.Ext.Q2) (es : List (Nat × Nat)) : Rat :=
  SectionI.HGT.qsum (es.map (fun p => SectionI.Ext.det2 (G p.1) (G p.2)))/2

def fixedPairs (v : Nat) : List (Nat × Nat) :=
  (nbF v).map (fun w => (lfE w v,lfE v w))

def toGlobalPair (j : Nat) (p : Nat × Nat) : Nat × Nat :=
  if j=0 then (guardOff j+p.1,guardOff j+p.2)
  else (guardOff j+p.2,guardOff j+p.1)

def helperPairCheck (j z : Nat) : Bool :=
  (fixedPairs (guardVertex (guardSpec j) z)).isPerm
    ((cycPairs (h1StarIndices.getD z [])).map (toGlobalPair j))

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000
theorem g0b0 : (List.range' 3 17).all (helperPairCheck 0)=true := by decide +kernel
theorem g0b1 : (List.range' 20 17).all (helperPairCheck 0)=true := by decide +kernel
theorem g0b2 : (List.range' 37 17).all (helperPairCheck 0)=true := by decide +kernel
theorem g0b3 : (List.range' 54 17).all (helperPairCheck 0)=true := by decide +kernel
theorem g1b0 : (List.range' 3 17).all (helperPairCheck 1)=true := by decide +kernel
theorem g1b1 : (List.range' 20 17).all (helperPairCheck 1)=true := by decide +kernel
theorem g1b2 : (List.range' 37 17).all (helperPairCheck 1)=true := by decide +kernel
theorem g1b3 : (List.range' 54 17).all (helperPairCheck 1)=true := by decide +kernel
theorem g2b0 : (List.range' 3 17).all (helperPairCheck 2)=true := by decide +kernel
theorem g2b1 : (List.range' 20 17).all (helperPairCheck 2)=true := by decide +kernel
theorem g2b2 : (List.range' 37 17).all (helperPairCheck 2)=true := by decide +kernel
theorem g2b3 : (List.range' 54 17).all (helperPairCheck 2)=true := by decide +kernel

theorem helper_pairs {j z : Nat} (hj : j<3) (hl : 3≤z) (hu : z<71) :
    (fixedPairs (guardVertex (guardSpec j) z)).Perm
      ((cycPairs (h1StarIndices.getD z [])).map (toGlobalPair j)) := by
  apply List.isPerm_iff.mp
  change helperPairCheck j z=true
  have h {a : Nat} (ha : a≤z) (hb : z<a+17) :
      (List.range' a 17).all (helperPairCheck j)=true → helperPairCheck j z=true := by
    intro hh
    apply List.all_eq_true.mp hh
    exact List.mem_range'.mpr ⟨z-a,by omega,by simp; omega⟩
  have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hj' with rfl|rfl|rfl
  · by_cases h0 : z<20
    · exact h (a:=3) hl h0 g0b0
    by_cases h1 : z<37
    · exact h (a:=20) (by omega) h1 g0b1
    by_cases h2 : z<54
    · exact h (a:=37) (by omega) h2 g0b2
    exact h (a:=54) (by omega) hu g0b3
  · by_cases h0 : z<20
    · exact h (a:=3) hl h0 g1b0
    by_cases h1 : z<37
    · exact h (a:=20) (by omega) h1 g1b1
    by_cases h2 : z<54
    · exact h (a:=37) (by omega) h2 g1b2
    exact h (a:=54) (by omega) hu g1b3
  · by_cases h0 : z<20
    · exact h (a:=3) hl h0 g2b0
    by_cases h1 : z<37
    · exact h (a:=20) (by omega) h1 g2b1
    by_cases h2 : z<54
    · exact h (a:=37) (by omega) h2 g2b2
    exact h (a:=54) (by omega) hu g2b3

#print axioms helper_pairs
end ConvexUnfolding.SectionK.RootHelpers
