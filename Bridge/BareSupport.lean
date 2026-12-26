import Bridge.Pinned

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
open SingleCut Plan Padded DyadicBounds
set_option maxHeartbeats 500000
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}
open SectionI.FixedSupportCompletion LiteralStellarBirth

def test (p q : Nat) :=
  ∀ f ∈ ColumnFaces.faces (Sequence.flags d),
    VertexSupport (upper d p q f) (bare (line d p q))

theorem test_star (fine : Precision d p q L) (base : test d p q)
    {v : Point d} (hv : v ∈ Sequence.order d) :
    ∀ t ∈ star d p q v, regularFace (line d p q) t := by
  intro t ht
  have pos := positive_star d fine v hv t ht
  obtain ⟨ts,_,h,_,_,geom⟩ := indexed d fine v hv
  rw [← geom] at ht
  obtain ⟨f,m,rfl⟩ := List.mem_map.mp ht
  exact ⟨pos,base f ((h f).mpr m).1⟩

theorem test_tip (fine : Precision d p q L) (base : test d p q)
    {f : Column.Triangle} (mem : f ∈ ColumnFaces.faces (Sequence.flags d)) (l : ι × Bool) :
    exactAt (upper d p q f) (point d p q (.Y l)) := by
  have y : Vertex.Y l ∈ Sequence.order d := by simpa using Sequence.listed d (.Y l)
  obtain ⟨hp,hq⟩ := pair_listed d l
  have gap : (source d p q (.P l)).1 - (source d p q (.Q l)).1 = radius p := by
    rw [on_line d fine _ hp,on_line d fine _ hq,split_gap]
  have small : radius p ≤ 1/4 := Rat.le_trans (radius_mono 2 p
    (by have := fine.fine; omega)) (by decide +kernel)
  exact tip_test (t:=triangle (vertex d p q) f)
    ⟨oriented d fine mem,base f mem⟩ (by rw [gap]; exact radius_pos p)
    (by rw [gap]; exact small) (source_mem d fine hp) (source_mem d fine hq)
    (test_star d fine base y) (anchor_all d fine l mem)

theorem test_point (fine : Precision d p q L) (base : test d p q)
    {f : Column.Triangle} (mem : f ∈ ColumnFaces.faces (Sequence.flags d))
    (v : Point d) (h : v ∈ Sequence.order d) :
    exactAt (upper d p q f) (point d p q v) := by
  by_cases col : onColumn d v
  · have hv : v ∈ column d := List.mem_filter.mpr ⟨h,col⟩
    rw [on_column d v hv]
    exact on_bare (base f mem) (source_mem d fine hv)
  · cases v with
    | Y l => exact test_tip d fine base mem l
    | _ => exact False.elim (col rfl)

theorem test_outside (fine : Precision d p q L) (base : test d p q)
    {f : Column.Triangle} (mem : f ∈ ColumnFaces.faces (Sequence.flags d))
    {out : List EFacet} (support : FixedSupports out) :
    VertexSupport (upper d p q f) (fixedPoints out) := by
  apply (roots_iff d fine support mem).mpr
  intro u hu
  apply base f mem
  rcases List.mem_cons.mp hu with rfl|h
  · simp [bare]
  rcases List.mem_cons.mp h with rfl|h
  · simp [bare]
  rw [List.mem_singleton] at h
  rw [h]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map_of_mem (a:=(SourcePlacement.rootY,0)) (by simp [line])))

theorem all_upper (fine : Precision d p q L) (base : test d p q)
    {out : List EFacet} (support : FixedSupports out) :
    ∀ f ∈ ColumnFaces.faces (Sequence.flags d),
      VertexSupport (upper d p q f)
        (fixedPoints out ++ (Sequence.order d).map (point d p q)) := by
  intro f mem u hu
  rcases List.mem_append.mp hu with left|right
  · exact test_outside d fine base mem support u left
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp right
    exact test_point d fine base mem v hv

end
end Bridge.Roof
