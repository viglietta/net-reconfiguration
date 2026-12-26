module

public import ConvexUnfolding.Nets.TheoremT.PortGeometry
public import ConvexUnfolding.Nets.Fibers.DiskFixed

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Cyclic orientations of the fixed exterior incidence table
A finite exact combinatorial check of the existing face and edge literals.
This does not enumerate exterior states or evaluate a numerical body.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData

/-- The inherited two-level lookup for the same face order. -/
def fixedFace (q : Nat) : Tri := lk 64 CF (0,0,0) q

theorem fixedFace_eq (q : Nat) : fixedFace q=F0 q := lkF q

def orientationPair (e fg : Nat × Nat) : Bool :=
  if isPortB e then true else
  let f := fixedFace fg.1
  let g := fixedFace fg.2
  ((Fib.DF.dirIn f e.1 e.2 && Fib.DF.dirIn g e.2 e.1) ||
   (Fib.DF.dirIn f e.2 e.1 && Fib.DF.dirIn g e.1 e.2)) &&
  (triList f).all (fun v => !(triList g).contains v || v==e.1 || v==e.2)

def orientationScan : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [],[] => true
  | e::es,f::fs => orientationPair e f && orientationScan es fs
  | _,_ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem orientation_checked : orientationScan extEdgesLit incLit=true := by decide +kernel

#print axioms fixedFace_eq
#print axioms orientation_checked
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
