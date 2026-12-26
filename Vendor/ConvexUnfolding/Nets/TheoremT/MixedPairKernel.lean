module
public import ConvexUnfolding.Nets.TheoremT.MixedRootLabels
public import ConvexUnfolding.Nets.TheoremT.MixedAxisWitness
public import ConvexUnfolding.Nets.TheoremT.MixedSourceShape
public import ConvexUnfolding.Nets.TheoremT.SourcePairRecords
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPlacement

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source and exterior pairs without a common root

The finite table supplies a strict separating side of the two reference
triangles. Their common coordinate lattice supplies the uniform area margin,
and their common rigid frame transports this margin into the checker's records.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.AffineNormalization
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorGrid ConvexUnfolding.SectionK.SourcePairs
noncomputable section

theorem common_root_indices (s e : Nat × Nat × Nat) (h : commonRoot s e=true) :
    ∃ i j : Fin 3, at3 s i.val<3 ∧ at3 s i.val=at3 e j.val := by
  obtain ⟨v,hv,h⟩ := List.any_eq_true.mp h
  obtain ⟨hlt,he⟩ := Bool.and_eq_true_iff.mp h
  have hs : ∃ i : Fin 3, at3 s i.val=v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  have hh : ∃ j : Fin 3, at3 e j.val=v := by
    simp only [Bool.or_eq_true,beq_iff_eq] at he
    rcases he with (h|h)|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := hh
  exact ⟨i,j,hi ▸ of_decide_eq_true hlt,hi.trans hj.symm⟩

theorem mixed_pair_margins_of_rows (rows : ∀ i k : Nat, i<7977 → k<5 → oneCheck i k=true)
    (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (e : W) (hd : SectionH.CountingExterior.ExteriorDecode.decode (srcN x) e=true)
    (f g : Nat) (hf : f≤2*srcN x) (hg : g<1797) (hnosh : NoCommonRoot (srcN x) f g) :
    let S := face (srcN x) (refP o) f
    let E := nominalLayout (refP o) (srcN x) e g
    MarginedAxis (sideGap x) S E ∨ MarginedAxis (sideGap x) E S := by
  intro S E
  obtain ⟨k,hk,u,v,hu,hv,hs⟩ := source_shape x src hx o href f hf
  have hP := actual_footprint coeffHeight x src hx o href
  obtain ⟨j,hj,_,he⟩ := ExteriorAtlas.table_corner_placement _ _ e hP hd g hg
  let row := encodeRow j.val g
  obtain ⟨hrow,hr⟩ := encode_row_bound j.val g j.isLt hg hj
  have tab : tabLabels g=F0 g := lkF g
  have ep (n : Fin 3) : corner E n=
      point (extPt (exteriorRow row).1 (at3 (tabLabels (exteriorRow row).2) n.val)) u v := by
    change corner (nominalLayout _ _ _ _) n=_
    rw [show exteriorRow row=(j.val,g) from hr,tab,exterior_points,nominal_corner_table]
    exact (he n).2
  have hm := mixed_axis row k S E u v hu hv
    (reference_source_positive coeffHeight x src hx o href f hf)
    (nominal_layout_positive _ _ _ hP hd g hg) (fun n => (hs n).1) ep
    (rows row k hrow hk)
  have dis : commonRoot (shape k) (tabLabels (exteriorRow row).2)≠true := by
    intro hc
    rw [show exteriorRow row=(j.val,g) from hr,tab] at hc
    obtain ⟨a,b,ha,hb⟩ := common_root_indices _ _ hc
    have heq := (hs a).2 ha
    exact hnosh a b (heq ▸ ha) (heq.trans hb)
  obtain ⟨_,_,hN,hT,hn,ht,_⟩ := reference_source_data coeffHeight x src hx o href
  rw [hN] at hn
  rw [hT] at ht
  have hden : 0<referenceDen x := Rat.mul_pos base_pos (factor_pos hn ht _)
  have gridS (i : Fin 3) : Grid (referenceDen x) (corner S i) := source_corner_grid x src hx o href f hf i
  have gridE (i : Fin 3) : Grid (referenceDen x) (corner E i) := by
    change Grid _ (corner (nominalLayout _ _ _ _) i)
    rw [nominal_corner_table]
    exact exterior_corner_combined x src hx o href e g hg i
  exact (hm.resolve_left dis).imp
    (lattice_axis _ _ hden (paid_side x hn ht) _ _ gridS gridE)
    (lattice_axis _ _ hden (paid_side x hn ht) _ _ gridE gridS)

theorem forward_mixed_pair_of_rows (rows : ∀ i k : Nat, i<7977 → k<5 → oneCheck i k=true)
    (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Q2)
    (hbound : SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V)
    (f g : Nat) (hf : f≤2*srcN x) (hg : g<1797) (hh : NoCommonRoot (srcN x) f g) :
    let fi := Labels.faceInTree x (FwdC.fwd (Labels.mesh x) x e σ β)
    let q := g+(2*srcN x+1)
    FwdB.CertAny Lay V (AdmW 4) (fi f) (fi q) (sideGap x) (rowGap x) ∨
    FwdB.CertAny Lay V (AdmW 4) (fi q) (fi f) (sideGap x) (rowGap x) := by
  intro fi q
  obtain ⟨o,s,t,ord,href,hs,hgram,hp⟩ := full_forward_frame x src e σ β hfwd Lay V hbound
  have sa (i : Fin 3) : corner (Lay (fi f)) ((ord f).index i)=
      normalize s t (corner (face (srcN x) (refP o) f) i) := by
    simpa only [referenceFace,if_pos hf] using hp f (by unfold nFaces; omega) i
  have ge : ¬q≤2*srcN x := by dsimp [q]; omega
  have gb : q<nFaces (srcN x) := by dsimp [q,nFaces]; omega
  have subq : q-(2*srcN x+1)=g := by dsimp [q]; omega
  have ea (i : Fin 3) : corner (Lay (fi q)) ((ord q).index i)=
      normalize s t (corner (nominalLayout (refP o) (srcN x) e g) i) := by
    simpa only [referenceFace,if_neg ge,subq] using hp q gb i
  exact (mixed_pair_margins_of_rows rows x src hfwd.1 o href e hfwd.2.1 f g hf hg hh).imp
    (fun h => axis_certificate s t hs hgram _ _ _ _ h Lay V (fi f) (fi q) (ord f) (ord q) sa ea)
    (fun h => axis_certificate s t hs hgram _ _ _ _ h Lay V (fi q) (fi f) (ord q) (ord f) ea sa)

#print axioms forward_mixed_pair_of_rows
end
end ConvexUnfolding.SectionK.MixedFaces
