module
public import ConvexUnfolding.Nets.Unfoldings.ReferenceAxis
public import ConvexUnfolding.Nets.TheoremT.SourceComparisonGrid
public import ConvexUnfolding.Nets.TheoremT.ExteriorSideGap
public import ConvexUnfolding.Nets.Unfoldings.SourcePairAxes
public import ConvexUnfolding.Nets.TheoremT.SourceKappa

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strict separating sides at the constructor's source-dependent scale

The positive area quantum applies to source and exterior corners together.
It prices all three comparisons when a lower source face lies strictly
below the radial edge of a higher source face on the other side.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourcePairs
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionJ
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionK.ExteriorGrid
noncomputable section

def referenceDen (x : W) := combinedDen (srcN x) (srcT x) (compressionBits (coeffHeight x))

theorem paid_side (x : W) (hn : 0<srcN x) (ht : 0<srcT x) :
    sideGap x≤1/(referenceDen x*referenceDen x) := by
  have hd := Rat.mul_pos base_pos (factor_pos hn ht (compressionBits (coeffHeight x)))
  exact Rat.le_trans (show sideGap x≤_ from Std.min_le_left)
    (SectionI.TheoremT.one_div_anti _ _ (Rat.mul_pos hd hd) (combined_area_bound _ _ _ hn ht))

theorem source_label_cases (N f : Nat) (hn : 0<N) (hf : f≤2*N) (k : Fin 3) :
    label N f k<3 ∨ 285≤label N f k ∧ label N f k<285+N := by
  have prev (i : Nat) (hi : i<N) : prevLabel i<3 ∨ 285≤prevLabel i ∧ prevLabel i<285+N := by
    unfold prevLabel; split <;> omega
  rcases fan_face N f hf with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨rfl⟩
  · rw [label,gen_left N i hi]
    rcases fin3_cases k with rfl|rfl|rfl
    · exact prev i hi
    · exact Or.inl (by decide : 0<3)
    · change 285+i<3 ∨ 285≤285+i ∧ 285+i<285+N; omega
  · rw [label,gen_right N i hi]
    rcases fin3_cases k with rfl|rfl|rfl
    · exact Or.inl (by decide : 1<3)
    · exact prev i hi
    · change 285+i<3 ∨ 285≤285+i ∧ 285+i<285+N; omega
  · rw [label,gen_base N hn]
    rcases fin3_cases k with rfl|rfl|rfl
    · exact Or.inl (by decide : 0<3)
    · exact Or.inl (by decide : 1<3)
    · change 284+N<3 ∨ 285≤284+N ∧ 284+N<285+N; omega

theorem source_corner_grid (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (f : Nat) (hf : f≤2*srcN x) (k : Fin 3) :
    Grid (referenceDen x) (corner (face (srcN x) (refP o) f) k) := by
  rw [corner_face]
  let w := label (srcN x) f k
  obtain ⟨_,_,hN,hT,hn,ht,_⟩ := reference_source_data coeffHeight x src hx o href
  rw [hN] at hn
  rw [hT] at ht
  rcases source_label_cases (srcN x) f hn hf k with hsmall|hlarge
  · have hp := (actual_footprint _ x src hx o href) w (by dsimp [w]; omega)
    rw [sourceShift_small _ _ (by dsimp [w]; omega)] at hp
    change Grid (referenceDen x) (refP o w)
    rw [hp]; exact exterior_combined (fp_grid w) _ _ _
  · change 285≤w ∧ w<285+srcN x at hlarge
    have he : 285+(w-285)=w := by omega
    have hp := Fib.SPos.refP_source coeffHeight x src hx o href (w-285) (by omega)
    rw [he,hN,hT] at hp
    change Grid (referenceDen x) (refP o w)
    rw [hp]; exact source_combined _ _ _ _ hn ht

theorem exterior_corner_combined (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (e : W) (f : Nat) (hf : f<1797) (k : Fin 3) :
    Grid (referenceDen x) (tableCorner (refP o) (srcN x) e f k) :=
  exterior_combined (table_corner_grid _ _ _ (actual_footprint _ x src hx o href) f hf k) _ _ _

theorem lattice_axis (D d : Rat) (hd : 0<D) (hmin : d≤1/(D*D)) (A B : Triangle Rat)
    (ha : ∀ k, Grid D (corner A k)) (hb : ∀ k, Grid D (corner B k))
    (h : StrictAxis A B) : MarginedAxis d A B := by
  obtain ⟨i,j,ha',hb'⟩ := h
  refine ⟨i,j,ha',?_⟩
  intro k
  have eq : -orient (corner A i) (corner A j) (corner B k)=
      orient (corner A j) (corner A i) (corner B k) := by unfold orient; grind
  rw [eq]
  apply Rat.le_trans hmin
  apply det_gap hd (grid_sub (ha i) (ha j)) (grid_sub (hb k) (ha j))
  change 0<orient (corner A j) (corner A i) (corner B k)
  rw [←eq]
  have h := hb' k
  grind

theorem source_pair_margins (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (f g : Nat) (hf : f≤2*srcN x) (hg : g≤2*srcN x) (hh : NoShared (srcN x) f g) :
    let S := face (srcN x) (refP o)
    MarginedAxis (sideGap x) (S f) (S g) ∨ MarginedAxis (sideGap x) (S g) (S f) := by
  intro S
  obtain ⟨_,_,hN,hT,hn,ht,_⟩ := reference_source_data coeffHeight x src hx o href
  rw [hN] at hn
  rw [hT] at ht
  have hd : 0<referenceDen x := Rat.mul_pos base_pos (factor_pos hn ht _)
  obtain ⟨h0,h1,_⟩ := reference_roots _ x src hx o href
  have hxpair := source_pair_axis _ hn _ h0 h1 (reference_descends _ x src hx o href) f g hf hg hh
  exact hxpair.imp (lattice_axis _ _ hd (paid_side x hn ht) _ _ (source_corner_grid x src hx o href f hf)
    (source_corner_grid x src hx o href g hg)) (lattice_axis _ _ hd (paid_side x hn ht) _ _
    (source_corner_grid x src hx o href g hg) (source_corner_grid x src hx o href f hf))

#print axioms source_pair_margins
end
end ConvexUnfolding.SectionK.SourcePairs
