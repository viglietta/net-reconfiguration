import Bridge.Reciprocal
import Bridge.ChainIndexed
import Bridge.ChainPositive

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceComparisonPyramid SourceReferenceGradients
open SourceCurvatureCycle SourceFanReferenceSupport PointwiseStellarAlgebra
open SingleCut Chain Chain.Patch Padded Lean.Grind
open SectionI.FixedSupportCompletion LiteralStellarBirth
set_option maxHeartbeats 450000

theorem last_column (flags : List Bool) {f : Column.Triangle} (h : f ∈ ColumnFaces.faces flags) :
    3 ≤ f.2.2 ∧ f.2.2 < 3 + ColumnFaces.number flags := by
  have steps (xs : List Bool) (a b : Nat) (lo : 3 ≤ a) (hi : a < b)
      (m : f ∈ ColumnFaces.series a b xs) :
      3 ≤ f.2.2 ∧ f.2.2 < b + xs.length + xs.count true := by
    induction xs generalizing a b with
    | nil =>
      rw [ColumnFaces.series,List.mem_singleton] at m
      subst f
      simp only [List.length_nil,List.count_nil,Nat.add_zero]
      exact ⟨lo,hi⟩
    | cons x xs ih =>
      rw [ColumnFaces.series,List.mem_append] at m
      rcases m with here | there
      · cases x <;> simp [ColumnFaces.block] at here ⊢ <;> grind
      · have t := ih b _ (by omega) (by split <;> omega) there
        cases x <;> simp at t ⊢ <;> omega
  rw [ColumnFaces.faces,List.mem_append] at h
  rcases h with here|there
  · simp at here
    unfold ColumnFaces.number
    grind
  · have t := steps flags 3 4 (by decide) (by decide) there
    unfold ColumnFaces.number
    omega

variable {ι : Type} (d : Problem ι) {p q L : Nat}

theorem last_source {f : Column.Triangle} (mem : f ∈ ColumnFaces.faces (Sequence.flags d)) :
    ∃ v ∈ Sequence.order d, Sequence.num d v = f.2.2 := by
  obtain ⟨low,hi⟩ := last_column _ mem
  have sz : ColumnFaces.number (Sequence.flags d) = count d := Sequence.flags_count d
  rw [sz] at hi
  obtain ⟨v,hv⟩ := Sequence.cover d _ hi (by omega)
  refine ⟨v,?_,hv⟩
  have b := List.getElem_mem (Sequence.valid_rank d v)
  rw [Sequence.recover] at b
  rcases List.mem_cons.mp b with rfl|t
  · rw [Sequence.left] at hv; omega
  rcases List.mem_cons.mp t with rfl|t
  · rw [Sequence.right] at hv; omega
  exact t

def plane (t : Stars.Face) : Facet :=
  let g := graphGradient t.1 t.2.1 t.2.2
  ⟨t.1,t.2.1,t.2.2,⟨-g.1,-g.2,1⟩⟩

theorem incidence (t : Stars.Face) (pos : ccw t) :
    signedSide (plane t) t.1 = 0 ∧ signedSide (plane t) t.2.1 = 0 ∧
      signedSide (plane t) t.2.2 = 0 := by
  obtain ⟨a,b⟩ := Faces.incidence t.1 t.2.1 t.2.2 (Rat.ne_of_gt pos)
  simp only [signedSide,dot3,sub3,plane,ExtraAngle.dot,ExtraAngle.sub,Faces.xy] at *
  grind only

noncomputable section
def upper (p q : Nat) (f : Column.Triangle) := plane (triangle (vertex d p q) f)

theorem oriented (h : Precision d p q L) {f : Column.Triangle}
    (mem : f ∈ ColumnFaces.faces (Sequence.flags d)) :
    ccw (triangle (vertex d p q) f) := by
  obtain ⟨v,hv,e⟩ := last_source d mem
  obtain ⟨ts,_,star,_,_,geom⟩ := indexed d h v hv
  apply positive_star d h v hv
  rw [← geom]
  exact List.mem_map_of_mem ((star f).mp ⟨mem,Or.inr (Or.inr e)⟩)

theorem roots_iff (h : Precision d p q L) {out : List EFacet} (support : FixedSupports out)
    {f : Column.Triangle} (mem : f ∈ ColumnFaces.faces (Sequence.flags d)) :
    VertexSupport (upper d p q f) (fixedPoints out) ↔
      VertexSupport (upper d p q f) [origin,port,thirdRoot] := by
  constructor
  · intro result x hx
    obtain ⟨_,_,a,b,c,_⟩ := support
    rcases List.mem_cons.mp hx with rfl|k
    · exact result _ a
    rcases List.mem_cons.mp k with rfl|k
    · exact result _ b
    rw [List.mem_singleton] at k
    exact k.symm ▸ result _ c
  · intro roots
    obtain ⟨v,hv,e⟩ := last_source d mem
    have eq := incidence _ (oriented d h mem)
    apply extend d h (f := upper d p q f) support (show (0:Rat) < 1 by decide) roots hv _ eq
    rw [← decode d v,e]
    exact eq.2.2
end
end Bridge.Roof
