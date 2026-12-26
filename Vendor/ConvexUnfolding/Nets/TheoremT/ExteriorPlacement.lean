module

public import ConvexUnfolding.Nets.TheoremT.ExteriorHinges
public import ConvexUnfolding.Nets.TheoremT.PortPlacement

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The whole decoded exterior is in the actual source frame
The root placements, all retained hinges, and decoder coverage are discharged.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

noncomputable section

/-- Every actual exterior triangle equals the literal decoded model triangle
under the same rigid map used for the actual source field. -/
theorem exterior_placement (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (hpatch : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (ordS ordE : Nat → Order)
    (hS : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ordS f).index k)=
        SourceFlat.label (srcN x) f k)
    (hE : ExteriorOrderLabels x mask ordE)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (hd : decode (srcN x) e=true) :
    ∀ f, f<1797 → permute (ordE f) (q (exteriorTreeFace x mask f))=
      mapTriangle (normalize (SourceFlat.face (srcN x) (refP o) 0)
        (permute (ordS 0) (q (Labels.faceInTree x mask 0))))
        (nominalLayout (refP o) (srcN x) e f) := by
  let s := SourceFlat.face (srcN x) (refP o) 0
  let t := permute (ordS 0) (q (Labels.faceInTree x mask 0))
  let Q := fun f => permute (ordE f) (q (exteriorTreeFace x mask f))
  let P := nominalLayout (refP o) (srcN x) e
  let R := fun f => mapTriangle (normalize s t) (P f)
  have hnd : Nondegenerate s := Rat.ne_of_gt
    (SourceFlat.reference_source_positive coeffHeight x src hx o href 0 (by omega))
  have hgram : RootGram s t := rootGram_of_corner_metrics t s
    (source_order_metric x src hx mask hr o q hq ordS hS 0 (by omega))
  have hm : ∀ i j, ModelAdj (refP o) (srcN x) e i j → ∀ k l : Fin 3,
      sq (sub (corner (Q j) l) (corner (Q j) k))=
        sq (sub (corner (R j) l) (corner (R j) k)) := by
    rintro i j ⟨h,hh,hij⟩ k l
    obtain ⟨hf,hg⟩ := selectedHinges_faces _ _ _ h hh
    have hj : j<1797 := by rcases hij with ⟨h1,h2⟩|⟨h1,h2⟩ <;> omega
    change sq (sub (corner (Q j) l) (corner (Q j) k))=
      sq (sub (corner (mapTriangle (normalize s t) (P j)) l) (corner (mapTriangle (normalize s t) (P j)) k))
    rw [corner_map,corner_map,normalize_squared_distance s t hnd hgram]
    exact exterior_order_metric x src hx mask hr o href q hq ordE hE e j hj k l
  have hh : ∀ i j, ModelAdj (refP o) (srcN x) e i j → ∃ a b c d : Fin 3, c≠d ∧
      corner (Q i) a=corner (Q j) c ∧ corner (Q i) b=corner (Q j) d ∧
      corner (R i) a=corner (R j) c ∧ corner (R i) b=corner (R j) d ∧
      Opposite (corner (Q j) c) (corner (Q j) d)
        (corner (Q i) (remaining a b)) (corner (Q j) (remaining c d)) ∧
      Opposite (corner (R j) c) (corner (R j) d)
        (corner (R i) (remaining a b)) (corner (R j) (remaining c d)) := by
    rintro i j ⟨h,hh,hij⟩
    obtain ⟨a,b,c,d,hab,hcd,hqa,hqb,hpa,hpb,hqo,hpo⟩ :=
      actual_nominal_hinge x src hx mask hr o href q hq ordE hE e he hd h hh
    have hra : corner (R h.1) a=corner (R h.2.1) c := by
      simp only [R,corner_map]
      exact congrArg (normalize s t) hpa
    have hrb : corner (R h.1) b=corner (R h.2.1) d := by
      simp only [R,corner_map]
      exact congrArg (normalize s t) hpb
    have hro : Opposite (corner (R h.1) a) (corner (R h.1) b)
        (corner (R h.1) (remaining a b)) (corner (R h.2.1) (remaining c d)) := by
      simpa only [R,P,corner_map] using normalize_opposite s t hnd hgram _ _ _ _ hpo
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨a,b,c,d,hcd,hqa,hqb,hra,hrb,?_,?_⟩
      · change Opposite (corner (Q h.2.1) c) (corner (Q h.2.1) d)
          (corner (Q h.1) (remaining a b)) (corner (Q h.2.1) (remaining c d))
        change corner (Q h.1) a=corner (Q h.2.1) c at hqa
        change corner (Q h.1) b=corner (Q h.2.1) d at hqb
        rw [← hqa,← hqb]
        exact hqo
      · simpa only [← hra,← hrb] using hro
    · exact ⟨c,d,a,b,hab,hqa.symm,hqb.symm,hra.symm,hrb.symm,
        opposite_symm _ _ _ _ hqo,opposite_symm _ _ _ _ hro⟩
  intro f hf
  obtain ⟨i,hi,hreach⟩ := decoded_model_reach (refP o) (srcN x) (Val.srcN_pos x src hx) e hd f hf
  exact hinge_graph_unique (ModelAdj (refP o) (srcN x) e) Q R (bridgeFace i)
    (port_placement x src hx mask hr o href q hq hpatch ordS ordE hS hE e he hd i hi) hm hh f hreach

/-- Exact strain and hinge agreement of the same actual field in table coordinates. -/
theorem actual_exterior_field (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FirstOrderField (Labels.recordInput x mask).length
      (DeterministicTreeChecker.parent (Labels.recordInput x mask))
      (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) q (Labels.recordHeight x o mask) U)
    (hpatch : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (ordS ordE : Nat → Order)
    (hS : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ordS f).index k)=SourceFlat.label (srcN x) f k)
    (hE : ExteriorOrderLabels x mask ordE)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (hd : decode (srcN x) e=true) :
    let s := SourceFlat.face (srcN x) (refP o) 0
    let t := permute (ordS 0) (q (Labels.faceInTree x mask 0))
    let V := exteriorFrameField s t x mask ordE U
    FieldStrain 1797 (nominalLayout (refP o) (srcN x) e)
      (nominalHeight (refP o) (refH o) (srcN x) e) 0 V ∧
      SelectedCornerGlued (refP o) (srcN x) e V := by
  exact ⟨exterior_order_field_strain x src hx mask hr o q U hU.2 ordE hE e _ _
      (exterior_placement x src hx mask hr o href q hq hpatch ordS ordE hS hE e he hd),
    actual_selected_corner_glued x src hx mask hr o U hU.1 ordE hE e he _ _⟩

#print axioms exterior_placement
#print axioms actual_exterior_field
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
