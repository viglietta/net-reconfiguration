import Bridge.ColumnOnly

namespace Bridge.Roof
open ConvexUnfolding SectionC SectionD SectionE RationalArea
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra Chain Chain.Patch Lean.Grind
open SingleCut Plan Padded DyadicBounds
set_option maxHeartbeats 500000
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}

def anchors (p q : Nat) (l : ι × Bool) (t : Stars.Face) :=
  pinned (line d p q) (plane t) (source d p q (.P l)) (source d p q (.Q l)) (rise d p q l)

theorem pair_listed (l : ι × Bool) :
    Vertex.P l ∈ column d ∧ Vertex.Q l ∈ column d := by
  obtain ⟨a,b,e⟩ := pair_in_column d l
  rw [e]; simp

theorem source_mem (fine : Precision d p q L) {v : Point d} (h : v ∈ column d) :
    source d p q v ∈ line d p q := by
  obtain ⟨a,b,cs,e,_⟩ := read d fine v h
  apply List.mem_of_mem_drop (i:=index d v)
  change _ ∈ window d p q v
  rw [source,e]
  simp

private theorem index_ne {v w : Point d} (h : v ∈ column d) (k : w ∈ column d) (n : v ≠ w) :
    index d v ≠ index d w := by
  classical
  intro eq
  unfold index at eq
  have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)
  have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr k)
  exact n (a.symm.trans ((by simp only [eq] :
    (column d)[(column d).idxOf v]'(List.idxOf_lt_length_iff.mpr h) =
    (column d)[(column d).idxOf w]'(List.idxOf_lt_length_iff.mpr k)).trans b))

private theorem decreasing {v w : Point d} (lt : index d v < index d w) :
    ordinate d p w < ordinate d p v := by
  have le := Rat.natCast_le_natCast.mpr (show index d v + 1 ≤ index d w from lt)
  rw [Rat.natCast_add,Rat.natCast_ofNat] at le
  have := Rat.mul_lt_mul_of_pos_right (show (index d v : Rat) < index d w by grind only)
    (radius_pos p)
  unfold ordinate
  grind only

theorem far_anchor (fine : Precision d p q L) (l : ι × Bool) {t : Stars.Face}
    {v : Point d} (h : v ∈ column d) (n : v ≠ .P l) (m : v ≠ .Q l)
    (c : corner (plane t) (point d p q v)) : anchors d p q l t := by
  have hp := (pair_listed d l).1
  have hq := (pair_listed d l).2
  rw [on_column d v h] at c
  refine Or.inr (Or.inr ⟨_,source_mem d fine h,c,?_⟩)
  rw [on_line d fine v h,on_line d fine _ hp,on_line d fine _ hq]
  have p1 := index_ne d h hp n
  have p2 := index_ne d h hq m
  have step := consecutive d l
  by_cases b : index d v < index d (.P l)
  · exact .inr (decreasing d b)
  · exact .inl (decreasing d (by omega))

private theorem near_anchor (fine : Precision d p q L) (l : ι × Bool) {t : Stars.Face}
    (h : t ∈ star d p q (.P l) ∨ t ∈ star d p q (.Q l)) : anchors d p q l t := by
  obtain ⟨a,x,z,b,cs,e,f,hx,hz,ord,_⟩ := group d fine l
  have ma : a ∈ line d p q := by
    apply List.mem_of_mem_drop (i:=index d (.P l))
    change a ∈ window d p q (.P l)
    rw [e]; simp
  have mb : b ∈ line d p q := by
    apply List.mem_of_mem_drop (i:=index d (.Q l))
    change b ∈ window d p q (.Q l)
    rw [f]; simp
  have sx : source d p q (.P l) = x := by rw [source,e]; rfl
  have sz : source d p q (.Q l) = z := by rw [source,f]; rfl
  have pinA (ha : corner (plane t) (samplePoint a)) : anchors d p q l t :=
    Or.inr (Or.inr ⟨a,ma,ha,.inr (by rw [sx]; exact ord.1)⟩)
  have pinB (hb : corner (plane t) (samplePoint b)) : anchors d p q l t :=
    Or.inr (Or.inr ⟨b,mb,hb,.inl (by rw [sz]; exact ord.2.2.1)⟩)
  have mate (j : t = (port,samplePoint x,samplePoint z)) : anchors d p q l t := by
    subst t
    apply Or.inr; apply Or.inl
    rw [sx,sz]
    exact ⟨.inl rfl,.inr (.inl rfl),.inr (.inr rfl)⟩
  have tipHere (j : t.2.2 = point d p q (.Y l)) : anchors d p q l t :=
    Or.inl (.inr (.inr j.symm))
  simp only [star,e,f,Stars.upper,Stars.lower,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h|h|h|h|h)|(h|h|h|h|h)
  · exact pinA (by rw [h]; exact .inl rfl)
  · exact tipHere (by rw [h])
  · exact tipHere (by rw [h])
  · exact mate h
  · exact pinA (by rw [h]; exact .inr (.inl rfl))
  · exact tipHere (by rw [h])
  · exact tipHere (by rw [h])
  · exact pinB (by rw [h]; exact .inr (.inr rfl))
  · exact pinB (by rw [h]; exact .inr (.inr rfl))
  · exact mate h

theorem in_star (fine : Precision d p q L) (v : Point d) (hv : v ∈ Sequence.order d)
    {f : Column.Triangle} (mem : f ∈ ColumnFaces.faces (Sequence.flags d))
    (num : Sequence.num d v = f.2.2) :
    triangle (vertex d p q) f ∈ star d p q v := by
  obtain ⟨ts,_,h,_,_,geom⟩ := indexed d fine v hv
  rw [← geom]
  exact List.mem_map_of_mem ((h f).mp ⟨mem,.inr (.inr num)⟩)

theorem anchor_all (fine : Precision d p q L) (l : ι × Bool)
    {f : Column.Triangle} (mem : f ∈ ColumnFaces.faces (Sequence.flags d)) :
    anchors d p q l (triangle (vertex d p q) f) := by
  obtain ⟨v,hv,num⟩ := last_source d mem
  have here := in_star d fine v hv mem num
  have c : corner (plane (triangle (vertex d p q) f)) (point d p q v) := by
    rw [← decode d v,num]
    exact .inr (.inr rfl)
  by_cases n : v = .P l
  · subst v; exact near_anchor d fine l (.inl here)
  by_cases m : v = .Q l
  · subst v; exact near_anchor d fine l (.inr here)
  by_cases col : onColumn d v
  · exact far_anchor d fine l (List.mem_filter.mpr ⟨hv,col⟩) n m c
  obtain ⟨k,rfl⟩ : ∃ k, v = .Y k := by
    cases v with
    | Y k => exact ⟨k,rfl⟩
    | _ => exact False.elim (col rfl)
  by_cases eq : k = l
  · subst k; exact .inl c
  have a := far_anchor d fine l (t:=triangle (vertex d p q) f)
    (pair_listed d k).1 (by simp [eq]) (by simp)
  have b := far_anchor d fine l (t:=triangle (vertex d p q) f)
    (pair_listed d k).2 (by simp) (by simp [eq])
  simp only [star,Stars.extraStar,List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with h|h|h
  · apply b; rw [h]; exact .inr (.inl rfl)
  · apply a; rw [h]; exact .inr (.inl rfl)
  · apply a; rw [h]; exact .inl rfl

end
end Bridge.Roof
