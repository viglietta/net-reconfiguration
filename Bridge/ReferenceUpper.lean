import Bridge.ChildPlanes

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
open SingleCut Plan Padded DyadicBounds
set_option maxHeartbeats 500000
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}
open SectionI.FixedSupportCompletion LiteralStellarBirth SourcePlacement

theorem all_splits (fine : Precision d p q L) : splits d p q := by
  intro l
  obtain ⟨a,x,z,b,cs,e,f,hx,hz,ord,kx,kz⟩ := group d fine l
  obtain ⟨hp,hq⟩ := pair_listed d l
  have sx : source d p q (.P l) = x := by rw [source,e]; rfl
  have sz : source d p q (.Q l) = z := by rw [source,f]; rfl
  have zx := column_zone d fine hp
  have zz := column_zone d fine hq
  rw [sx] at zx
  rw [sz] at zz
  have up := unchanged d fine _ hp
  have down := unchanged d fine _ hq
  simp [e,f,regular,Stars.plain] at up down
  have tx := mass_pair d fine hp (pair_weight d l).1
  have tz := mass_pair d fine hq (pair_weight d l).2
  rw [← kx] at tx
  rw [← kz] at tz
  have tip := tilt_size d fine l
  dsimp only at tip
  rw [← hx,← hz] at tip
  obtain ⟨r,s,m⟩ := tip
  have t1 := bend d fine.two s m ord zx up.1 up.2.1 tx
  have t2 := bend d fine.two s m ord.2 zz down.1 down.2.1 tz
  have sm : x.1-z.1 ≤ 1/4 := by
    rw [hx,hz,split_gap]
    exact Rat.le_trans (radius_mono 2 p (by have := fine.fine; omega)) (by decide +kernel)
  have fold : Fold (line d p q) a x z b (rise d p q l) := by
    have sep := ord.2.1
    exact ⟨⟨by grind only,sm,r⟩,ord.1,ord.2.2.1,yorder_positive x _ ord.2,
      Rat.le_trans zz.2.1 (by decide +kernel : centerY ≤ 1),up.1,up.2.1,down.2.1,s,
      t1.1,t2.1,t2.2⟩
  simp only [star,point,sx,sz]
  exact fold.supports

theorem upper_support (fine : Precision d p q L)
    {out : List EFacet} (support : FixedSupports out) :
    ∀ f ∈ ColumnFaces.faces (Sequence.flags d),
      VertexSupport (upper d p q f)
        (fixedPoints out ++ (Sequence.order d).map (point d p q)) :=
  support_from_splits d fine (all_splits d fine) support

end
end Bridge.Roof
