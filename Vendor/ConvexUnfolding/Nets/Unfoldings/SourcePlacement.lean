module

public import ConvexUnfolding.Nets.Unfoldings.SourceHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# One common rigid placement for the complete actual source patch
The retained source graph is the
literal source part of the mask; all corner orders and edges are actual
checker records. The proof is uniform in source size.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.RationalTriangleTransfer
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.MaskAdapter
  ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionJ.Fib ConvexUnfolding.SectionG.SourcePatchLabels
  ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

theorem source_patch_placement (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (hpatch : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask)) :
    ∃ ord : Nat → Order,
      (∀ f, f≤2*srcN x → ∀ k : Fin 3,
        Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
          SourceFlat.label (srcN x) f k) ∧
      (∀ f, f≤2*srcN x →
        permute (ord f) (q (Labels.faceInTree x mask f))=
          mapTriangle (normalize (SourceFlat.face (srcN x) (Ext.refP o) 0)
            (permute (ord 0) (q (Labels.faceInTree x mask 0))))
            (SourceFlat.face (srcN x) (Ext.refP o) f)) := by
  obtain ⟨ord,hord⟩ := source_record_orders x src hx mask hr
  let Q := fun f => permute (ord f) (q (Labels.faceInTree x mask f))
  let P := SourceFlat.face (srcN x) (Ext.refP o)
  have hnd : Nondegenerate (P 0) := by
    have hp := SourceFlat.reference_source_positive Ext.coeffHeight x src hx o href 0 (by omega)
    change orient (P 0).a (P 0).b (P 0).c≠0
    intro hz
    change 0<orient (P 0).a (P 0).b (P 0).c at hp
    rw [hz] at hp
    exact Rat.lt_irrefl hp
  have hm : ∀ f, f<2*srcN x+1 → ∀ k l : Fin 3,
      sq (sub (corner (Q f) l) (corner (Q f) k))=
        sq (sub (corner (P f) l) (corner (P f) k)) := by
    intro f hf k l
    exact source_order_metric x src hx mask hr o q hq ord hord f (by omega) k l
  have hplace := hinge_graph_normalize (2*srcN x+1)
    (GAdj (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask)) Q P 0 (by omega) hnd hm
  apply Exists.intro ord
  refine ⟨hord,?_⟩
  have he : ∀ f g, GAdj (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask) f g →
      g<2*srcN x+1 ∧ ∃ a b c d : Fin 3, c≠d ∧
        corner (Q f) a=corner (Q g) c ∧ corner (Q f) b=corner (Q g) d ∧
        corner (P f) a=corner (P g) c ∧ corner (P f) b=corner (P g) d ∧
        Opposite (corner (Q g) c) (corner (Q g) d)
          (corner (Q f) (remaining a b)) (corner (Q g) (remaining c d)) ∧
        Opposite (corner (P g) c) (corner (P g) d)
          (corner (P f) (remaining a b)) (corner (P g) (remaining c d)) := by
    rintro f g ⟨i,k,hi,hk,hb,hfg⟩
    obtain ⟨_,hf,hg,_⟩ := label_incidence (srcN x) i k hi hk
    have hbit : mask.getD (srcPos (srcN x) (3*i+k)) false=true := by
      unfold srcPart at hb
      rw [bit_ofFn _ _ (by omega)] at hb
      exact hb
    obtain ⟨a,b,c,d,hab,hcd,hqa,hqb,hpa,hpb,hqo,hpo⟩ :=
      source_order_hinges x src hx mask hr o href q hq ord hord i k hi hk hbit
    change corner (Q _) a=corner (Q _) c at hqa
    change corner (Q _) b=corner (Q _) d at hqb
    change corner (P _) a=corner (P _) c at hpa
    change corner (P _) b=corner (P _) d at hpb
    rcases hfg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨by omega,a,b,c,d,hcd,hqa,hqb,hpa,hpb,?_,?_⟩
      · simpa only [← hqa,← hqb] using hqo
      · simpa only [← hpa,← hpb] using hpo
    · exact ⟨by omega,c,d,a,b,hab,hqa.symm,hqb.symm,hpa.symm,hpb.symm,
        opposite_symm _ _ _ _ hqo,opposite_symm _ _ _ _ hpo⟩
  intro f hf
  exact hplace he f (hpatch.2.2 f hf)

#print axioms source_patch_placement
end
end ConvexUnfolding.SectionJ.Development
