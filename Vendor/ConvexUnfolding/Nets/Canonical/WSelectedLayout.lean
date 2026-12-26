module

public import ConvexUnfolding.Nets.Canonical.WSelectedRecords
public import ConvexUnfolding.Nets.Canonical.WTreePlacement
public import ConvexUnfolding.Nets.Canonical.WTreeA

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The fixed W layouts in the canonical traversal

Both layout witnesses name the original finite trees and the actual traversal
records of the parsed input. The single normalizing isometry is determined
by the W root, independently of the root used by the checker.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatBind ConvexUnfolding.SectionI.PropW.IdentCore ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.SectionI.TheoremT

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure WSelectedLayout (x : W) (o : SectionD.BinarySourceAssembly.Output) where
  part : List Nat
  loc : Nat → Nat
  n : Nat
  root : Nat
  fc : Nat → Tri3
  piece : Nat → Nat
  order : Nat → Order
  steps : List Step
  listed : Nat → Nat × Nat × Nat
  nh : Nat
  idx : Nat → Nat
  isPart : part∈parts x
  member : ∀ i, i<n → Ext.phiN (srcN x) (loc i)∈part
  ordered : ∀ i, i<n → wRecordOrder x part loc fc i (order i)
  footprint : ∀ i, i<n → ∀ k, k<3 → FlatBind.flatQ (FlatSep.pt (cid fc i k))=
    pieceMap (piece i) (Ext.refP o (wOriginalLabel x (cid fc i k)))
  rootLt : root<n
  rootND : Nondegenerate (wPhysicalTriangle fc root)
  ready : readyRun [] steps=true
  covered : ∀ g, g<n → g∈steps.map sG
  bounded : ∀ s∈steps, sG s<n ∧ sF s<n
  kept : ∀ s∈steps, sG s≠sF s →
    let re := fun g => Ext.phiN (srcN x) (loc g)
    (re (sG s),re (sF s))∈Ext.retainedPairs (srcN x) CanB.e0 ∨
      (re (sF s),re (sG s))∈Ext.retainedPairs (srcN x) CanB.e0
  hinges : ∀ s∈steps, wListedHinge fc listed nh root idx s=true
  labels : steps.all (wLabelledHinge fc)=true
  depth : Nat → Nat
  control : ∀ s∈steps, wBoundStep fc depth s=true
  rootEdge : psq (sub (cpt fc root 1) (cpt fc root 0))≠0

theorem w_layout_bounds_a : stepsA.all (fun s => decide (sG s<1750 ∧ sF s<1750))=true := by decide +kernel
theorem w_layout_bounds_b : stepsB.all (fun s => decide (sG s<49 ∧ sF s<49))=true := by decide +kernel
theorem w_layout_coverage_b : (List.range 49).all ((stepsB.map sG).contains)=true := by decide +kernel
theorem w_layout_ready_b : readyRun [] stepsB=true := by decide +kernel

def wLayoutA (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) : WSelectedLayout x o where
  part := wPartA x
  loc := locA
  n := 1750
  root := 1748
  fc := fcA
  piece := fun g => (infoA' g).1
  order := wOrderA x src hx
  steps := stepsA
  listed := hsA
  nh := 1749
  idx := lk 0 wHingeMapA
  isPart := List.mem_cons_self ..
  member := by
    intro i hi
    apply List.mem_map.mpr
    refine ⟨_,?_,rfl⟩
    by_cases h : i<1748
    · exact (bindA i h).2.2.1
    · rcases (show i=1748 ∨ i=1749 by omega) with rfl|rfl <;> decide +kernel
  ordered := w_order_A x src hx
  footprint := fun g hg k hk => w_a_reference_point H x src hx o hr g k hg hk
  rootLt := by decide
  rootND := by unfold Nondegenerate; decide +kernel
  ready := a_ready
  covered := a_face_covered
  bounded := fun s hs => of_decide_eq_true (List.all_eq_true.mp w_layout_bounds_a s hs)
  kept := w_retained_a x src hx
  hinges := w_hinge_A
  labels := w_labels_A
  depth := wDepthA
  control := w_step_A
  rootEdge := by decide +kernel

def wLayoutB (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o) : WSelectedLayout x o where
  part := wPartB x
  loc := locB
  n := 49
  root := 24
  fc := fcB
  piece := fun g => (infoB' g).1
  order := wOrderB x src hx
  steps := stepsB
  listed := hsB
  nh := 48
  idx := lk 0 wHingeMapB
  isPart := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  member := fun i hi => List.mem_map.mpr ⟨_,(bindB i hi).2.2.1,rfl⟩
  ordered := w_order_B x src hx
  footprint := fun g hg k hk => w_b_reference_point H x src hx o hr g k hg hk
  rootLt := by decide
  rootND := by unfold Nondegenerate; decide +kernel
  ready := w_layout_ready_b
  covered := fun g hg => List.contains_iff_mem.mp (List.all_eq_true.mp w_layout_coverage_b g (List.mem_range.mpr hg))
  bounded := fun s hs => of_decide_eq_true (List.all_eq_true.mp w_layout_bounds_b s hs)
  kept := w_retained_b x src hx
  hinges := w_hinge_B
  labels := w_labels_B
  depth := wDepthB
  control := w_step_B
  rootEdge := by decide +kernel

theorem w_layout_field_hinge (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x d.part) (viewPoint x (canonicalA x d.part) (canonicalG x) o) L)
    (hU : FirstOrderField (canonicalInput x d.part).length (DeterministicTreeChecker.parent (canonicalInput x d.part))
      (DeterministicTreeChecker.left (canonicalInput x d.part)) (DeterministicTreeChecker.right (canonicalInput x d.part))
      L (viewHeight x (canonicalA x d.part) (canonicalG x) o) U)
    (s : Step) (hs : s∈d.steps) (hn : sG s≠sF s)
    (a b c e : Fin 3) (ha : a.val=sKa s) (hb : b.val=sKb s) (hc : c.val=sFa s) (he : e.val=sFb s) :
    let r := wRecord x d.part d.loc
    let X := fun g k => corner (wPullRecord r d.order L g) k
    let F := fun g k => U (r g) ((d.order g).inverse.index k)
    X (sG s) a=X (sF s) c ∧ X (sG s) b=X (sF s) e ∧
      F (sG s) a=F (sF s) c ∧ F (sG s) b=F (sF s) e ∧
      Opposite (X (sG s) a) (X (sG s) b) (X (sG s) (remaining a b)) (X (sF s) (remaining c e)) := by
  intro r X F
  obtain ⟨hg,hf⟩ := d.bounded s hs
  have ht := w_retained_traversal x src hx d.part d.isPart _ _ (d.member _ hg) (d.member _ hf) (d.kept s hs hn)
  simpa only [X,F,wPullRecord,corner_permute] using w_field_on_named_step x src hx o d.part d.isPart L U
    d.fc s (r (sG s)) (r (sF s)) (d.order (sG s)) (d.order (sF s)) ht hL hU
    (d.ordered _ hg) (d.ordered _ hf) (List.all_eq_true.mp d.labels s hs) hn a b c e ha hb hc he

/-- Every selected W face uses exactly the rigid motion fixed by its own W root. -/
theorem w_layout_placement (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x d.part) (viewPoint x (canonicalA x d.part) (canonicalG x) o) L)
    (hU : FirstOrderField (canonicalInput x d.part).length (DeterministicTreeChecker.parent (canonicalInput x d.part))
      (DeterministicTreeChecker.left (canonicalInput x d.part)) (DeterministicTreeChecker.right (canonicalInput x d.part))
      L (viewHeight x (canonicalA x d.part) (canonicalG x) o) U) :
    let Q := wPullRecord (wRecord x d.part d.loc) d.order L
    let P := wPhysicalTriangle d.fc
    ∀ g, g<d.n → Q g=mapTriangle (normalize (P d.root) (Q d.root)) (P g) := by
  intro Q P g hg
  apply w_tree_placement d.steps d.root d.n d.ready _ d.rootLt Q P d.rootND _ _ g (d.covered g hg)
  · intro s hs h
    have ht := d.hinges s hs
    simp only [wListedHinge,h,ite_true,decide_eq_true_eq] at ht
    exact h.trans ht.1
  · intro i hi
    exact w_selected_record_metric x o d.part d.fc d.loc i (d.piece i) d.order (d.ordered i hi)
      (full_view_record_lt x src hx d.part d.isPart _ (d.member i hi)) L hL (d.footprint i hi)
  · intro s hs hn
    have hh := d.hinges s hs
    have ht := hh
    simp only [wListedHinge,hn,ite_false,decide_eq_true_eq] at ht
    obtain ⟨_,_,ha,hb,_,hc,he,_⟩ := ht
    let a : Fin 3 := ⟨sKa s,ha⟩
    let b : Fin 3 := ⟨sKb s,hb⟩
    let c : Fin 3 := ⟨sFa s,hc⟩
    let e : Fin 3 := ⟨sFb s,he⟩
    obtain ⟨hneq,_,h0,h1,ho⟩ := w_flat_retained_hinge d.fc d.listed d.nh d.root d.idx s hh hn a b c e rfl rfl rfl rfl
    obtain ⟨h2,h3,_,_,hq⟩ := w_layout_field_hinge x src hx o d L U hL hU s hs hn a b c e rfl rfl rfl rfl
    refine ⟨(d.bounded s hs).1,c,e,a,b,hneq,h2.symm,h3.symm,?_,?_,opposite_symm _ _ _ _ hq,?_⟩
    · simpa only [P,w_phys_corner] using h0.symm
    · simpa only [P,w_phys_corner] using h1.symm
    · simpa only [P,w_phys_corner] using opposite_symm _ _ _ _ ho

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.wLayoutA
#print axioms ConvexUnfolding.SectionJ.Canonical.wLayoutB
#print axioms ConvexUnfolding.SectionJ.Canonical.w_layout_placement
