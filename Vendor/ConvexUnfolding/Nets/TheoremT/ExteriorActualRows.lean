module

public import ConvexUnfolding.Nets.TheoremT.ExteriorActualSelector
public import ConvexUnfolding.Nets.TheoremT.ActualContactRows
public import ConvexUnfolding.Nets.TheoremT.SourceActualBounds

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Signed rows of the original exterior corner field

At a common contact, subtracting the third-port motion makes the same
translation at both corners. Its contribution cancels from their difference.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionI.Fib.MC
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.SourceMassBounds

noncomputable section

def fieldRow (Z : Nat → Fin 3 → Q2) (f g : Nat) (r : Row) : Rat :=
  det2 r.2.2 (sub2 (Z g ⟨r.2.1%3,Nat.mod_lt _ (by decide)⟩)
    (Z f ⟨r.1%3,Nat.mod_lt _ (by decide)⟩))

theorem located_corner (P : Nat → Q2) (N : Nat) (e : W) (f : Nat) (k : Fin 3) :
    corner (nominalLayout P N e f) k=(layoutTri P N e f).getD k.val (0,0) := by
  rcases fin3_cases k with rfl|rfl|rfl <;> rfl

theorem sourceRow_fieldRow (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : W)
    (hP : FootprintAt P N) (s0 s : Rat) (m0 m : Q2)
    (u : Nat → Nat → Q2) (Z : Nat → Fin 3 → Q2)
    (hsel : ∀ f, f<1797 → ∀ k : Fin 3,
      sourceValue P H N e s0 s m0 m f k.val=inPortTwoFrame P N e u Z f k)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    sourceRow P H N e s0 s m0 m f g r=fieldRow Z f g r := by
  obtain ⟨hf,hg,ha,hb,hcommon,_⟩ := isRow_geometry P N e hP f g r hr
  let a : Fin 3 := ⟨r.1,ha⟩
  let b : Fin 3 := ⟨r.2.1,hb⟩
  have hp : corner (nominalLayout P N e f) a=corner (nominalLayout P N e g) b := by
    rw [located_corner,located_corner]
    exact hcommon
  unfold sourceRow fieldRow
  simp only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  change det2 r.2.2 (sub2 (sourceValue P H N e s0 s m0 m g b.val)
    (sourceValue P H N e s0 s m0 m f a.val))=det2 r.2.2 (sub2 (Z g b) (Z f a))
  rw [hsel g hg b,hsel f hf a,normalized_corner,normalized_corner,hp]
  apply congrArg (det2 r.2.2)
  apply Prod.ext <;> simp only [sub2] <;> grind

/-- Every emitted row satisfies the quantitative error estimate in the same
actual checker field, before rigid-motion subtraction and for every decoded e.
The load premise is the literal sum of weights assigned to owner zero. -/
theorem actual_row_error (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : ConvexUnfolding.SectionJ.Fib.RefTreeGeometry
      (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FirstOrderField (Labels.recordInput x mask).length
      (DeterministicTreeChecker.parent (Labels.recordInput x mask))
      (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) q (Labels.recordHeight x o mask) U)
    (hpatch : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (own : List Nat)
    (hcut : ThreeRootCut (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (hown : IsOwnerWord (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask) own)
    (hno2 : ∀ z, Capped.src (srcN x) z → ownM own z≠2)
    (hload : SATWeights.choose o.compiled.weights (Capped.ownerMask (srcN x) own 0)=srcT x)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (hd : decode (srcN x) e=true) :
    ∃ ordS ordE : Nat → Order,
      (∀ f, f≤2*srcN x → ∀ k : Fin 3,
        Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ordS f).index k)=
          SourceFlat.label (srcN x) f k) ∧ ExteriorOrderLabels x mask ordE ∧
      let s := SourceFlat.face (srcN x) (refP o) 0
      let t := permute (ordS 0) (q (Labels.faceInTree x mask 0))
      let Z := exteriorFrameField s t x mask ordE U
      ∀ f g r, IsRow (refP o) (srcN x) e f g r →
        Bounded (fieldRow Z f g r-rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r)
          (1984*massBudget (srcT x) (compressionBits (coeffHeight x))) := by
  obtain ⟨ordS,ordE,hS,hE,hs,hsel⟩ := actual_selector x src hx mask hr o href q hq U hU
    hpatch own hcut hown hno2 e he hd
  refine ⟨ordS,ordE,hS,hE,?_⟩
  let s := SourceFlat.face (srcN x) (refP o) 0
  let t := permute (ordS 0) (q (Labels.faceInTree x mask 0))
  let V := sourceFrameField s t x mask ordS U
  let Z := exteriorFrameField s t x mask ordE U
  let u := sourceU (srcN x) V
  let κ := Capped.curv (srcN x) (refP o) u
  let A := Capped.selected (srcN x) own 0
  let B := Capped.sources (srcN x)
  let s0 := Capped.mass A κ
  let st := Capped.mass B κ
  let m0 := Capped.moment A (refP o) κ
  let mt := Capped.moment B (refP o) κ
  let E := massBudget (srcT x) (compressionBits (coeffHeight x))
  have hs0 : Bounded (s0-nuC) E := by
    have hh := Capped.reference_selected_mass coeffHeight x src hx o href V hs own 0 1 (by simpa using hload)
    change Bounded (s0-1*nuC) E at hh
    simpa only [Rat.one_mul] using hh
  have hst : Bounded (st-3*nuC) E := Capped.reference_total_mass coeffHeight x src hx o href V hs
  have hm0 := Capped.reference_selected_moment coeffHeight x src hx o href V hs own 0
  have hmt := Capped.reference_total_moment coeffHeight x src hx o href V hs
  change ∀ f g r, IsRow (refP o) (srcN x) e f g r →
    Bounded (fieldRow Z f g r-rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r) (1984*E)
  intro f g r hrow
  rw [← sourceRow_fieldRow (refP o) (refH o) (srcN x) e (actual_footprint coeffHeight x src hx o href)
    s0 st m0 mt u Z hsel f g r hrow]
  exact actual_sourceRow_error x src hx o href e s0 st m0 mt hs0 hst hm0 hmt f g r hrow

#print axioms actual_row_error
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
