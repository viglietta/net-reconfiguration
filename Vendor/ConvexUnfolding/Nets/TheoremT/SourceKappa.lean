module

public import ConvexUnfolding.Nets.TheoremT.SourceStrain
public import ConvexUnfolding.Nets.Registered.ShadowConstruct

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual source field has the constructor's scanned curvatures

All four formerly separate inputs of `KP.kap_scan` are discharged. The only
field premise is the zero-normalized strain of the same literal source fan.
The positive curvature margin is then inherited from the actual dictionary
scan of the same fixed reference output.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionC ConvexUnfolding.SectionD
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionG.SourcePatchLabels
open ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionB.FiniteSchedule
open SourceReferenceSplice SourceOverlay SourceFinitePrecision SourceTargets SourceMassBounds
  SourceCurvatureMargin SourcePlacement SourcePlacementInputs SourceConstructor CircuitProgram FixedAssociation
  KeyedInterpreter SourceIncidence

theorem reference_source_data (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) :
    run [] MacroCircuitData.program=some o.environment ∧
      KeyedInterpreter.history (MacroStores.initial o.environment o.compiled.weights.length)
        (fixedOperations o.compiled.weights.length
          (Con.relief (srcN x) (srcT x) (1/DyadicBounds.power (reliefExponent (H x)))))=
        some o.fixedState ∧
      o.compiled.weights.length=srcN x ∧ o.compiled.target=srcT x ∧
      0<o.compiled.weights.length ∧ 0<o.compiled.target ∧
      (∀ w, w∈o.compiled.weights → 0<w) ∧ o.compiled.weights.sum=3*o.compiled.target := by
  obtain ⟨o',ho',_,_,_,hrun,hkey,_⟩ := Con.construct_spec x src hx
    (compressionBits (H x)) (1/DyadicBounds.power (reliefExponent (H x)))
  have he : o'=o := Option.some.inj (ho'.symm.trans href)
  subst o'
  obtain ⟨_,hT,hN,_,hn,hw,hs,ht,_⟩ := Con.source_link x src hx _ _ o href
  refine ⟨hrun,?_,hN,hT,hn,ht,hw,hs⟩
  rw [hN]
  exact hkey

def referenceCurvatures (H : W → Nat) (x : W) (o : BinarySourceAssembly.Output) : List Rat :=
  compiledCurvatures rootY
    (initialBits o.compiled.target o.compiled.weights.length (compressionBits (H x)))
    (sourceTargets o.compiled.target (compressionBits (H x)) o.compiled.weights)

theorem reference_curvature_scan (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) :
    ActualSourceCurvatures.curvatureList (Con.pointStore o (compressionBits (H x)))
      (fullLabels (srcN x)) 285 (srcN x)=some (referenceCurvatures H x o) := by
  obtain ⟨hrun,hkey,hN,_,hn,ht,hw,hs⟩ := reference_source_data H x src hx o href
  have h := ActualSourceCurvatures.actual_source_curvatures o.environment hrun o.compiled.target
    (compressionBits (H x)) o.compiled.weights _ o.fixedState hkey hn ht hw hs
  simpa only [referenceCurvatures,Con.pointStore,hN] using h

theorem reference_curvature_bounds (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) :
    (referenceCurvatures H x o).length=srcN x ∧
      (∀ k, k∈referenceCurvatures H x o → halfMass (srcT x)<k) ∧
      (referenceCurvatures H x o).sum<4*nu := by
  obtain ⟨hrun,hkey,hN,hT,hn,ht,hw,hs⟩ := reference_source_data H x src hx o href
  have hscan := reference_curvature_scan H x src hx o href
  have hscan' : ActualSourceCurvatures.curvatureList
      (macroOverlay o.fixedState o.compiled.target (compressionBits (H x)) o.compiled.weights
        (initialBits o.compiled.target o.compiled.weights.length (compressionBits (H x))))
      (fullLabels o.compiled.weights.length) 285 o.compiled.weights.length=
      some (referenceCurvatures H x o) := by
    simpa only [Con.pointStore,hN] using hscan
  have hb := ActualSourceCurvatures.actual_scanned_curvature_margin o.environment hrun
    o.compiled.target (compressionBits (H x)) o.compiled.weights _ o.fixedState hkey hn ht hw hs
    (referenceCurvatures H x o) hscan'
  rw [hT] at hb
  exact ⟨(SSrc.curvatureList_get _ _ _ _ _ hscan).1,hb⟩

/-- Exact source curvature scan for the actual field, with every gradient,
edge and decomposition premise derived from its source-corner strain. -/
theorem reference_source_kap_scan (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (V : Nat → Fin 3 → Point Rat)
    (hs : FieldStrain (2*srcN x+1) (face (srcN x) (Ext.refP o))
      (fun F k => Ext.refH o (label (srcN x) F k)) 0 V)
    (rest : Nat → Nat → Nat) (ks : List Rat)
    (hk : ActualSourceCurvatures.curvatureList (Con.pointStore o (compressionBits (H x)))
      (fullLabels (srcN x)) 285 (srcN x)=some ks) (i : Nat) (hi : i<srcN x) :
    kap (Ext.refP o) (sourceU (srcN x) V) (DS.lfP (srcN x) rest)
      (285+i) (DS.nbS (srcN x) (285+i))=ks.getD i 0 := by
  have hnd : ∀ F, F≤2*srcN x → Nondegenerate (face (srcN x) (Ext.refP o) F) := by
    intro F hF
    have h := reference_source_positive H x src hx o href F hF
    unfold Nondegenerate
    grind
  apply KP.kap_scan (Ext.refP o) (sourceU (srcN x) V) rest id _ (srcN x) ks hk i hi
    (sourceGradient (srcN x) (Ext.refP o) (Ext.refH o))
    (sourceRotation (srcN x) (Ext.refP o) (Ext.refH o) V)
  · intro f hf
    change sourceGradient (srcN x) (Ext.refP o) (Ext.refH o) (KP.faceIdx (srcN x) f)=_
    rw [sourceGradient,(source_faceIdx_inverse (srcN x) i hi f hf).1]
    exact reference_dictionary_gradient H x src hx o href f (List.mem_filter.mp hf).1
  · exact source_neighbor_sq (srcN x) (Ext.refP o) hnd rest i hi
  · exact source_edge_decomposition (srcN x) (Val.srcN_pos x src hx)
      (Ext.refP o) (Ext.refH o) V hnd hs rest i hi
  · exact source_gradients_compatible (srcN x) (Ext.refP o) (Ext.refH o) hnd rest i hi

/-- The `hκ` margin needed by H2(b), now attached to the actual source strain. -/
theorem reference_source_hkappa (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (V : Nat → Fin 3 → Point Rat)
    (hs : FieldStrain (2*srcN x+1) (face (srcN x) (Ext.refP o))
      (fun F k => Ext.refH o (label (srcN x) F k)) 0 V)
    (rest : Nat → Nat → Nat) (i : Nat) (hi : i<srcN x) :
    halfMass (srcT x)<kap (Ext.refP o) (sourceU (srcN x) V) (DS.lfP (srcN x) rest)
      (285+i) (DS.nbS (srcN x) (285+i)) := by
  rw [reference_source_kap_scan H x src hx o href V hs rest (referenceCurvatures H x o)
    (reference_curvature_scan H x src hx o href) i hi]
  obtain ⟨hlen,hpos,_⟩ := reference_curvature_bounds H x src hx o href
  apply hpos
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

#print axioms reference_curvature_scan
#print axioms reference_source_kap_scan
#print axioms reference_source_hkappa
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
