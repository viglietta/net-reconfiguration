module
public import ConvexUnfolding.Nets.Fibers.FootprintG4
public import ConvexUnfolding.Nets.Fibers.Lemma43
public import ConvexUnfolding.Nets.Heights.ReliefSelection
public import ConvexUnfolding.Nets.Heights.Curvature
public import ConvexUnfolding.Nets.Exterior.ExteriorMesh

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The three baseline stars in the registered exterior

The curvature polynomial uses the archived face order, constant height
records and three individual stellar responses. Each coefficient is
checked over exact rationals at the nine literal triangles.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootBaseline
open ConvexUnfolding.SectionC.DyadicBounds (power)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (F0)
open ConvexUnfolding.SectionH.FixedSupport.Cert (vtab glob)
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.ReliefSelection (baselineFactor)

def ring (c : Nat) : List Nat :=
  match c with | 0 => [137,138,139] | 1 => [141,142,143] | _ => [283,284,285]

def faces (c : Nat) := (ring c).map F0

def fixedRecord (v : Nat) := vtab.getD v Fib.G4.zrec

def baseHeight (v : Nat) : Rat := (fixedRecord v).h0.val*(1/(glob.dh:Rat))

def response (c v : Nat) : Rat := if v=Fib.L43.baseOf c then 1 else 0

def coefficientCheck (c v : Nat) : Bool :=
  let r := fixedRecord v
  decide (v<285 ∧ r.dm=0 ∧ r.g.val=0 ∧
    (r.b0.val:Rat)*power 350*(1/(glob.dh:Rat))=(if c=0 then response c v else 0) ∧
    (r.b1.val:Rat)*power 350*(1/(glob.dh:Rat))=(if c=1 then response c v else 0) ∧
    (r.b2.val:Rat)*power 350*(1/(glob.dh:Rat))=(if c=2 then response c v else 0))

def patchCheck (c : Nat) : Bool := (faces c).all (fun f => [f.1,f.2.1,f.2.2].all (coefficientCheck c))

def polynomialCheck (c : Nat) : Bool :=
  decide (curvB Fib.G4.pt (faces c) baseHeight baseHeight=0 ∧
    curvSym Fib.G4.pt (faces c) baseHeight (response c)=0 ∧
    curvB Fib.G4.pt (faces c) (response c) (response c)=1/baselineFactor c)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem baseline_patch_checks : (List.range 3).all patchCheck=true := by decide +kernel

theorem baseline_polynomial_checks : (List.range 3).all polynomialCheck=true := by decide +kernel

theorem baseline_vertex_check {c v : Nat} (hc : c<3) {f : Nat × Nat × Nat}
    (hf : f∈faces c) (hv : v∈[f.1,f.2.1,f.2.2]) : coefficientCheck c v=true := by
  have h := List.all_eq_true.mp baseline_patch_checks c (List.mem_range.mpr hc)
  exact List.all_eq_true.mp (List.all_eq_true.mp h f hf) v hv

theorem baseline_polynomial (c : Nat) (hc : c<3) (R : Rat) :
    starCurv Fib.G4.pt (faces c) (fun w => baseHeight w+R*response c w) =
      R*R/baselineFactor c := by
  have ok := List.all_eq_true.mp baseline_polynomial_checks c (List.mem_range.mpr hc)
  unfold polynomialCheck at ok
  obtain ⟨h0,h1,h2⟩ := _root_.of_decide_eq_true ok
  unfold curvSym at h1
  unfold starCurv
  simp only [curvB_addL,curvB_addR,curvB_smulL,curvB_smulR,h0,h2]
  simp only [Rat.div_def,Rat.one_mul] at *
  grind

#print axioms baseline_polynomial
end ConvexUnfolding.SectionK.RootBaseline
