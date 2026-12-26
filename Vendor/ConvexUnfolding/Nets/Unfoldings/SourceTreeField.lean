module

public import ConvexUnfolding.Nets.Unfoldings.SourceFrameData
public import ConvexUnfolding.Nets.TheoremT.SourceKappa

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source-star curvature in the actual checker face numbering
The vertex field is the inherited uOf applied to the actual record labels.
Corner-order transport identifies it with the literal source field at every
incident endpoint; the complete curvature sum therefore uses the same field.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
  ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionJ.TheoremT
  ConvexUnfolding.SectionJ.TheoremT.SourcePhase

noncomputable section

def sourceCornerField (x mask : W) (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat) :
    Nat → Fin 3 → Point Rat := fun f k => U (Labels.faceInTree x mask f) ((ord f).index k)

def treeVertexField (x mask : W) (U : Nat → Fin 3 → Point Rat) : Nat → Nat → Point Rat :=
  CT.uOf (Labels.recordLabel x mask) U

theorem tree_source_corner_value (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k)
    (f : Nat) (hf : f≤2*srcN x) (k : Fin 3) :
    treeVertexField x mask U (Labels.faceInTree x mask f) (SourceFlat.label (srcN x) f k)=
      sourceU (srcN x) (sourceCornerField x mask ord U) f (SourceFlat.label (srcN x) f k) := by
  rw [sourceU_corner (srcN x) (Val.srcN_pos x src hx) _ f hf k]
  unfold treeVertexField sourceCornerField
  rw [←hord f hf k]
  exact CT.uOf_corner (Labels.recordLabel x mask) U _
    (Labels.record_labels_distinct x src hx mask hr _
      (full_face_tree_lt x src hx mask hr f (by unfold Ext.nFaces; omega))) _

theorem tree_source_edge_values (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k)
    (rest : Nat → Nat → Nat) (i : Nat) (hi : i<srcN x) (w : Nat)
    (hw : w∈DS.nbS (srcN x) (285+i)) (F : Nat)
    (hF : F=DS.lfP (srcN x) rest (285+i) w ∨ F=DS.lfP (srcN x) rest w (285+i)) :
    treeVertexField x mask U (Labels.faceInTree x mask F) (285+i)=
      sourceU (srcN x) (sourceCornerField x mask ord U) F (285+i) ∧
    treeVertexField x mask U (Labels.faceInTree x mask F) w=
      sourceU (srcN x) (sourceCornerField x mask ord U) F w := by
  obtain ⟨a,b,c,d,_,_,ha,hb,hc,hd⟩ := source_neighbor_corners (srcN x) rest i hi w hw
  obtain ⟨hf,hg⟩ := DS.lfP_src_face (srcN x) rest i hi w hw
  have he : ∀ F, F≤2*srcN x → ∀ k : Fin 3,
      treeVertexField x mask U (Labels.faceInTree x mask F) (SourceFlat.label (srcN x) F k)=
        sourceU (srcN x) (sourceCornerField x mask ord U) F (SourceFlat.label (srcN x) F k) :=
    tree_source_corner_value x src hx mask hr ord U hord
  rcases hF with heq|heq
  · rw [heq]
    exact ⟨by simpa only [ha] using he _ hf a,by simpa only [hb] using he _ hf b⟩
  · rw [heq]
    exact ⟨by simpa only [hc] using he _ hg c,by simpa only [hd] using he _ hg d⟩

theorem tree_source_curvature (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k)
    (P : Nat → Point Rat) (rest : Nat → Nat → Nat) (i : Nat) (hi : i<srcN x) :
    kap P (treeVertexField x mask U)
      (fun a b => Labels.faceInTree x mask (DS.lfP (srcN x) rest a b))
      (285+i) (DS.nbS (srcN x) (285+i))=
    kap P (sourceU (srcN x) (sourceCornerField x mask ord U)) (DS.lfP (srcN x) rest)
      (285+i) (DS.nbS (srcN x) (285+i)) := by
  unfold kap
  apply lsum_congr
  intro w hw
  have hL := tree_source_edge_values x src hx mask hr ord U hord rest i hi w hw _ (Or.inl rfl)
  have hR := tree_source_edge_values x src hx mask hr ord U hord rest i hi w hw _ (Or.inr rfl)
  simp only [rotOf,hL.1,hL.2,hR.1,hR.2]

theorem actual_tree_source_hkappa (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o)
    (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k)
    (hs : FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (Ext.refP o))
      (fun f k => Ext.refH o (SourceFlat.label (srcN x) f k)) 0 (sourceCornerField x mask ord U))
    (rest : Nat → Nat → Nat) (i : Nat) (hi : i<srcN x) :
    ConvexUnfolding.SectionC.SourceCurvatureMargin.halfMass (srcT x)<
      kap (Ext.refP o) (treeVertexField x mask U)
        (fun a b => Labels.faceInTree x mask (DS.lfP (srcN x) rest a b))
        (285+i) (DS.nbS (srcN x) (285+i)) := by
  rw [tree_source_curvature x src hx mask hr ord U hord (Ext.refP o) rest i hi]
  exact reference_source_hkappa Ext.coeffHeight x src hx o href _ hs rest i hi

#print axioms tree_source_curvature
#print axioms actual_tree_source_hkappa
end
end ConvexUnfolding.SectionJ.Development
