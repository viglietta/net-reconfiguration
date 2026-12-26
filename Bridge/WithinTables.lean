import ConvexUnfolding.Nets.Canonical.WSelectedLayout
import Bridge.WithinBinding
import Bridge.EmitPorts

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

open SectionI.PropW.IdentCore SectionI.Interface
open SingleCut SectionJ.TheoremT.SourcePhase
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

structure Table where
  loc : Nat → Nat
  n : Nat
  root : Nat
  fc : Nat → Tri3
  steps : List Step
  listed : Nat → Nat × Nat × Nat
  nh : Nat
  idx : Nat → Nat
  record : ∀ g, g < n → Match fc loc g
  rootLt : root < n
  rootLoc : loc root = 0 ∨ loc root = bridgeFace 0 + 3
  rootFlat : ∀ k, wFlatPoint fc root k = wNominalPoint (mark fc root k)
  ready : readyRun [] steps = true
  covered : ∀ g, g < n → g ∈ steps.map sG
  bounded : ∀ s ∈ steps, sG s < n ∧ sF s < n
  kept : ∀ s ∈ steps, sG s ≠ sF s →
    (loc (sG s),loc (sF s)) ∈ Ext.localPairs CanB.e0 ∨
      (loc (sF s),loc (sG s)) ∈ Ext.localPairs CanB.e0
  hinges : ∀ s ∈ steps, wListedHinge fc listed nh root idx s = true
  labels : steps.all (wLabelledHinge fc) = true
  depth : Nat → Nat
  control : ∀ s ∈ steps, wBoundStep fc depth s = true
  rootEdge : psq (sub (cpt fc root 1) (cpt fc root 0)) ≠ 0

def leftTable : Table where
  loc := locA
  n := 1750
  root := 1748
  fc := fcA
  steps := stepsA
  listed := hsA
  nh := 1749
  idx := lk 0 wHingeMapA
  record := matchA
  rootLt := by decide
  rootLoc := .inl (by decide +kernel)
  rootFlat k := by rcases fin3_cases k with rfl|rfl|rfl <;> decide +kernel
  ready := a_ready
  covered := a_face_covered
  bounded := fun s hs => of_decide_eq_true (List.all_eq_true.mp w_layout_bounds_a s hs)
  kept := fun s hs hn => w_hinge_pair fcA locA hsA 1749 1748 _ s
    (w_hinge_A s hs) hn hingesA_retained
  hinges := w_hinge_A
  labels := w_labels_A
  depth := wDepthA
  control := w_step_A
  rootEdge := by decide +kernel

def rightTable : Table where
  loc := locB
  n := 49
  root := 24
  fc := fcB
  steps := stepsB
  listed := hsB
  nh := 48
  idx := lk 0 wHingeMapB
  record := matchB
  rootLt := by decide
  rootLoc := .inr (by decide +kernel)
  rootFlat k := by rcases fin3_cases k with rfl|rfl|rfl <;> decide +kernel
  ready := w_layout_ready_b
  covered := fun g hg => List.contains_iff_mem.mp
    (List.all_eq_true.mp w_layout_coverage_b g (List.mem_range.mpr hg))
  bounded := fun s hs => of_decide_eq_true (List.all_eq_true.mp w_layout_bounds_b s hs)
  kept := fun s hs hn => w_hinge_pair fcB locB hsB 48 24 _ s
    (w_hinge_B s hs) hn hingesB_retained
  hinges := w_hinge_B
  labels := w_labels_B
  depth := wDepthB
  control := w_step_B
  rootEdge := by decide +kernel

end
end Bridge.Forward.Within
