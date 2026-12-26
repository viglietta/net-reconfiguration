module

public import ConvexUnfolding.Nets.Unfoldings.SourceCutScale

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual projected source-face areas at the cut scale

The base triangle has determinant equal to its third vertex's height.
Each other fan triangle has determinant half the vertical spacing.
The first source uses the fixed root-to-center spacing.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceCut
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.SectionC ConvexUnfolding.SectionC.SourcePlacement
  ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionI
  ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionJ.TheoremT.SourcePhase

theorem first_spacing (N T L : Nat) (hn : 0<N) (ht : 0<T) :
    2*areaFloor N T L < rootY-literalSourceY N T L 0 := by
  rw [literalSourceY_eq,sourceY_first]
  have hu := (areaFloor_bounds N T L hn ht).2
  have hfixed : 2*(1/power 150)<rootY-centerY := by decide +kernel
  grind

theorem later_spacing (N T L i : Nat) (hn : 0<N) (ht : 0<T) :
    2*areaFloor N T L < literalSourceY N T L i-literalSourceY N T L (i+1) := by
  rw [Place.spacing_eq N T L i hn ht,areaFloor_eq]
  have hfixed : 2*(1/power 150)<centerY/1000000 := by decide +kernel
  have h := Rat.mul_lt_mul_of_pos_right hfixed (Place.zOf_pos N T L hn ht)
  grind

theorem reference_source_area (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (f : Nat) (hf : f≤2*srcN x) :
    let t := SourceFlat.face (srcN x) (Ext.refP o) f
    areaFloor (srcN x) (srcT x) (compressionBits (H x)) < orient t.a t.b t.c := by
  let N := srcN x
  let T := srcT x
  let L := compressionBits (H x)
  let y := literalSourceY N T L
  obtain ⟨_,_,hN,hT,hn,ht,_,_⟩ := reference_source_data H x src hx o href
  have hn' : 0<N := by change 0<srcN x; omega
  have ht' : 0<T := by change 0<srcT x; omega
  have point (i : Nat) (hi : i<N) : Ext.refP o (285+i)=(1/2,y i) := by
    have hi' : i<o.compiled.weights.length := by rw [hN]; exact hi
    simpa only [hN,hT] using SPos.refP_source H x src hx o href i hi'
  obtain ⟨h0,h1,h2⟩ := SourceFlat.reference_roots H x src hx o href
  change areaFloor N T L <
    orient (SourceFlat.face N (Ext.refP o) f).a (SourceFlat.face N (Ext.refP o) f).b
      (SourceFlat.face N (Ext.refP o) f).c
  change f≤2*N at hf
  by_cases hb : f=2*N
  · rw [hb,SourceFlat.face_base N _ hn',show 284+N=285+(N-1) by omega,
      point (N-1) (by omega),h0,h1]
    have hy : delta/2 < y (N-1) := Place.sourceY_gt N T L _ hn' ht' (by omega)
    have hfixed : 1/power 150 < delta/2 := by decide +kernel
    have hbnd := (areaFloor_bounds N T L hn' ht').2
    simp only [orient]
    grind
  · let i := f/2
    have hi : i<N := by dsimp [i]; omega
    have hprev : ∃ v, Ext.refP o (SourceFlat.prevLabel i)=(1/2,v) ∧
        2*areaFloor N T L < v-y i := by
      cases he : i with
      | zero =>
        exact ⟨rootY,h2,first_spacing N T L hn' ht'⟩
      | succ j =>
        rw [SourceFlat.prev_next]
        exact ⟨y j, point j (by omega), later_spacing N T L j hn' ht'⟩
    obtain ⟨v,hpv,hgap⟩ := hprev
    have hpi := point i hi
    by_cases he : f%2=0
    · have hfi : f=2*i := by dsimp [i]; omega
      rw [hfi,SourceFlat.face_left N _ i hi,hpv,hpi,h0]
      simp only [orient]
      grind
    · have hfi : f=2*i+1 := by dsimp [i]; omega
      rw [hfi,SourceFlat.face_right N _ i hi,hpv,hpi,h1]
      simp only [orient]
      grind

#print axioms reference_source_area
end ConvexUnfolding.SectionJ.Development.SourceCut
