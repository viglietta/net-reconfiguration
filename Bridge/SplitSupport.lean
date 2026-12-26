import Bridge.PlainSupport

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
open SingleCut Plan Padded DyadicBounds
set_option maxHeartbeats 500000
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}
open SectionI.FixedSupportCompletion LiteralStellarBirth

def splits (p q : Nat) :=
  ∀ l, ∀ t ∈ star d p q (.Y l), straight d p q t

theorem replaced (fine : Precision d p q L) (h : splits d p q) (l : ι × Bool) :
    (∀ t ∈ star d p q (.P l), straight d p q t) ∧
    (∀ t ∈ star d p q (.Q l), straight d p q t) := by
  obtain ⟨a,x,z,b,cs,e,f,_⟩ := group d fine l
  obtain ⟨hp,hq⟩ := pair_listed d l
  have up := unchanged d fine _ hp
  have down := unchanged d fine _ hq
  have new := h l
  have sx : source d p q (.P l) = x := by rw [source,e]; rfl
  have sz : source d p q (.Q l) = z := by rw [source,f]; rfl
  simp [e,f,regular,Stars.plain] at up down
  simp [star,point,sx,sz,Stars.extraStar] at new
  simp [star,e,f,point,sx,sz,Stars.upper,Stars.lower]
  exact ⟨⟨up.1,new.2.2,new.2.1,up.2.2.1,up.2.2.2⟩,
    ⟨new.2.1,new.1,down.2.1,down.2.2.1,down.2.2.2⟩⟩

theorem test_of_splits (fine : Precision d p q L) (h : splits d p q) : test d p q := by
  intro f mem
  obtain ⟨v,hv,num⟩ := last_source d mem
  have u := in_star d fine v hv mem num
  have main : ∀ t ∈ star d p q v, straight d p q t := by
    have base (yes : onColumn d v) :=
      unchanged d fine v (List.mem_filter.mpr ⟨hv,yes⟩)
    cases v with
    | P l => exact (replaced d fine h l).1
    | Q l => exact (replaced d fine h l).2
    | Y l => exact h l
    | _ => exact base rfl
  exact main _ u

theorem split_iff (fine : Precision d p q L) : test d p q ↔ splits d p q := by
  refine ⟨?_,test_of_splits d fine⟩
  intro h l t ht
  have mem : Vertex.Y l ∈ Sequence.order d := by simpa using Sequence.listed d (.Y l)
  exact (test_star d fine h mem t ht).2

theorem support_from_splits (fine : Precision d p q L) (h : splits d p q)
    {out : List EFacet} (support : FixedSupports out) :
    ∀ f ∈ ColumnFaces.faces (Sequence.flags d),
      VertexSupport (upper d p q f)
        (fixedPoints out ++ (Sequence.order d).map (point d p q)) :=
  all_upper d fine (test_of_splits d fine h) support

end
end Bridge.Roof
