module
public import ConvexUnfolding.Nets.Fibers.DiskFixed

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact edge-length and face-area bounds on all candidate root cuts
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootCutGeometry
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionC.DyadicBounds

def tableArea (f : Nat) : Rat :=
  let t := F0 f
  orient (G4.pt t.1) (G4.pt t.2.1) (G4.pt t.2.2)

private def candidateCheck (c y : Nat) : Bool :=
  decide (10 ≤ y) && decide (y < 217) && (DF.nbF y).contains c &&
    decide (0 < sq (sub (G4.pt y) (G4.pt c))) && decide (sq (sub (G4.pt y) (G4.pt c)) < 32) &&
    decide (1/power 150 < tableArea (DF.lfE c y)) && decide (1/power 150 < tableArea (DF.lfE y c))

set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

private theorem check0 : (G4.candidates 0).all (candidateCheck 0) = true := by decide +kernel
private theorem check1 : (G4.candidates 1).all (candidateCheck 1) = true := by decide +kernel
private theorem check2 : (G4.candidates 2).all (candidateCheck 2) = true := by decide +kernel

theorem candidate_table (c y : Nat) (hc : c=0 ∨ c=1 ∨ c=2) (hy : y ∈ G4.candidates c) :
    10 ≤ y ∧ y < 217 ∧ c ∈ DF.nbF y ∧
    0 < sq (sub (G4.pt y) (G4.pt c)) ∧ sq (sub (G4.pt y) (G4.pt c)) < 32 ∧
    1/power 150 < tableArea (DF.lfE c y) ∧ 1/power 150 < tableArea (DF.lfE y c) := by
  have h : candidateCheck c y = true := by
    rcases hc with rfl|rfl|rfl
    · exact List.all_eq_true.mp check0 y hy
    · exact List.all_eq_true.mp check1 y hy
    · exact List.all_eq_true.mp check2 y hy
  unfold candidateCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,n⟩,u⟩,v⟩,l⟩,r⟩ := h
  exact ⟨a,b,n,u,v,l,r⟩

#print axioms candidate_table
end ConvexUnfolding.SectionK.RootCutGeometry
