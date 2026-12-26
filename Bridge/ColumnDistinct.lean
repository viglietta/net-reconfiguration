import Bridge.ReferenceUpper

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
open SingleCut Plan Padded DyadicBounds
set_option maxHeartbeats 500000
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}
open ExtraAngle (alpha beta)

theorem source_inj (fine : Precision d p q L) {v w : Point d} (hv : v ∈ column d)
    (hw : w ∈ column d) (e : (source d p q v).1 = (source d p q w).1) : v = w := by
  classical
  rw [on_line d fine _ hv,on_line d fine _ hw,ordinate,ordinate] at e
  have rp := radius_pos p
  have eq : (index d v:Rat) = index d w := by
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by grind only) rp)
      (Rat.le_of_mul_le_mul_right (by grind only) rp)
  have k : index d v = index d w := Nat.le_antisymm
    (Rat.natCast_le_natCast.mp (by rw [eq]; exact Rat.le_refl))
    (Rat.natCast_le_natCast.mp (by rw [eq]; exact Rat.le_refl))
  unfold index at k
  have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
  have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw)
  exact a.symm.trans ((by simp only [k] :
    (column d)[(column d).idxOf v]'(List.idxOf_lt_length_iff.mpr hv) =
    (column d)[(column d).idxOf w]'(List.idxOf_lt_length_iff.mpr hw)).trans b)

theorem tip_geometry (fine : Precision d p q L) (l : ι × Bool) :
    let t := point d p q (.Y l)
    let x := source d p q (.P l)
    0 < t.z ∧ 0 < t.x ∧ t.x < 1/2 ∧ t.y = t.x*(2*x.1-radius p) := by
  obtain ⟨hp,hq⟩ := pair_listed d l
  have gap : (source d p q (.P l)).1 - (source d p q (.Q l)).1 = radius p := by
    rw [on_line d fine _ hp,on_line d fine _ hq,split_gap]
  have xp := (column_zone d fine hp).2.2.1
  have zp := (column_zone d fine hq).2.2.1
  have pos := (tilt_size d fine l).1
  have sm : radius p ≤ 1/4 := Rat.le_trans
    (radius_mono 2 p (by have := fine.fine; omega)) (by decide +kernel)
  have rp := radius_pos p
  have b : 0 < beta (source d p q (.P l)).1 (source d p q (.Q l)).1 ∧
      beta (source d p q (.P l)).1 (source d p q (.Q l)).1 < 1/2 := by
    unfold ExtraAngle.beta ExtraAngle.alpha
    grind only
  have y := Rat.mul_pos b.1
    (show 0 < (source d p q (.P l)).2 + (source d p q (.Q l)).2 by grind only)
  simp only [point,Faces.tip,ExtraAngle.extra,ExtraAngle.add,ExtraAngle.column,
    ExtraAngle.L,ExtraAngle.scale]
  grind only

private theorem classify (v : Point d) (hv : v ∈ Sequence.order d) :
    v ∈ column d ∨ ∃ l, v = .Y l := by
  cases v with
  | Y l => exact .inr ⟨l,rfl⟩
  | _ => exact .inl (List.mem_filter.mpr ⟨hv,rfl⟩)

theorem positive_z (fine : Precision d p q L) {v : Point d} (h : v ∈ Sequence.order d) :
    0 < (point d p q v).z := by
  rcases classify d v h with a|⟨l,rfl⟩
  · rw [on_column d v a]
    exact (column_zone d fine a).2.2.1
  · exact (tip_geometry d fine l).1

theorem points_inj (fine : Precision d p q L) {v w : Point d}
    (hv : v ∈ Sequence.order d) (hw : w ∈ Sequence.order d)
    (e : point d p q v = point d p q w) : v = w := by
  have col {u : Point d} (h : u ∈ column d) : (point d p q u).x = 1/2 := by
    rw [on_column d u h]; rfl
  rcases classify d v hv with a|⟨l,rfl⟩ <;> rcases classify d w hw with b|⟨r,rfl⟩
  · rw [on_column d v a,on_column d w b] at e
    exact source_inj d fine a b (congrArg Q3.y e)
  · have u := (tip_geometry d fine r).2.2.1
    rw [← e,col a] at u
    exact False.elim ((Rat.ne_of_lt u) rfl)
  · have u := (tip_geometry d fine l).2.2.1
    rw [e,col b] at u
    exact False.elim ((Rat.ne_of_lt u) rfl)
  · obtain ⟨_,pr,_,yr⟩ := tip_geometry d fine r
    have yl := (tip_geometry d fine l).2.2.2
    rw [e] at yl
    have eq : (source d p q (.P l)).1 = (source d p q (.P r)).1 := by
      exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by grind only) pr)
        (Rat.le_of_mul_le_mul_right (by grind only) pr)
    have same := source_inj d fine (pair_listed d l).1 (pair_listed d r).1 eq
    cases same
    rfl

end
end Bridge.Roof
