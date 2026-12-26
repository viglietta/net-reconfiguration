import Bridge.FanBlocks

namespace Bridge.Correct
open SingleCut Plan Padded ConvexUnfolding SectionC RationalArea SpatialDevelopmentCertificate
open SourceReferenceGradients SourcePlacement SourceCurvatureCycle DyadicBounds
open Chain Chain.Patch SectionI GuardErrors ColumnStars
noncomputable section
set_option maxHeartbeats 450000

variable {ι : Type} (d : Problem ι) {p q L A k : Nat}
  {P : Nat → Q3} (installed : Installed d p q k P)
  (fine : Precision d p q L) (a : 2*count d+606 ≤ A) (u : 2*count d+605 ≤ 2*k)
  (dev : deviation A k ≤ radius (p+4))
  (ready : ∀ l, (apex d p q (Con.squeezeOf k) l).Ready)

include installed fine a u dev ready in
theorem series_area (pre post : List (Point d)) (v : Point d)
    (e : column d = pre ++ v::post) (t : Column.Triangle)
    (ht : t ∈ ColumnFaces.series (Sequence.num d v) (next ((pre++[v]).map (mark d)))
      (post.map (mark d))) : HasArea P t := by
  induction post generalizing pre v with
  | nil =>
    simp only [List.map_nil,ColumnFaces.series,List.mem_singleton] at ht
    have mv : v ∈ column d := by rw [e]; simp
    obtain ⟨δ,pos,_,cert⟩ := last_fan d fine a u dev e
    rw [ht,HasArea,installed.left,installed.right,installed.atNum,on_column _ _ _ _ _ mv]
    exact ⟨δ,pos,cert⟩
  | cons w post ih =>
    have more : column d = (pre++[v]) ++ w::post := by simpa using e
    have num := number d (pre++[v]) post w more
    rw [List.map_cons,ColumnFaces.series,List.mem_append] at ht
    rcases ht with block|tail
    · rw [←num] at block
      exact block_area d installed fine a u dev ready e t block
    · apply ih (pre++[v]) w more
      rw [num,List.map_append (l₁:=pre++[v]),List.map_singleton,next_step]
      exact tail

include installed fine a u dev ready in
theorem all_area (t : Column.Triangle) (ht : t ∈ ColumnFaces.faces (Sequence.flags d)) :
    HasArea P t := by
  let rest := (Sequence.middle d ++ [Vertex.last]).filter (onColumn d)
  have first : column d = .first::rest := by
    simp only [column,Sequence.order,List.filter_cons,onColumn,ite_true,rest]
  have flags := (schedule d).1
  rw [first,List.map_cons,List.cons.injEq] at flags
  have point3 : P 3 = spine d p q (Con.squeezeOf k) .first := by
    have mem : Vertex.first ∈ column d := by rw [first]; simp
    rw [←Sequence.first d,installed.atNum,on_column _ _ _ _ _ mem]
  rw [ColumnFaces.faces,List.mem_append] at ht
  rcases ht with top|tail
  · obtain ⟨_,fan⟩ := first_fan d fine a u dev first
    simp only [List.mem_cons,List.not_mem_nil,or_false] at top
    rcases top with rfl|rfl
    · rw [HasArea,installed.right,installed.root,point3]
      exact fan.rat_right
    · rw [HasArea,installed.root,installed.left,point3]
      exact fan.rat_left
  · apply series_area d installed fine a u dev ready [] rest .first first
    rw [Sequence.first,flags.2]
    exact tail

end
end Bridge.Correct

namespace Bridge.Concrete
open SingleCut Padded ConvexUnfolding SectionC RationalArea BinaryTarget
open SourceReferenceGradients SourcePlacement DyadicBounds
open SectionI GuardErrors
noncomputable section
set_option maxHeartbeats 450000

variable {n : Nat} (I : Instance n) (p q H k : Nat) {L A : Nat}

theorem installed (outside : Nat → Q3) :
    Correct.Installed I.problem p q k (pointAt (physical I p q k outside)) := by
  obtain ⟨l,r⟩ := roots I p q k outside
  refine ⟨l,r,?_,?_⟩
  · rw [read_point I p q k outside (by omega : 2 < 901 + count I.problem),
      vertex,Correct.positions,ite_eq_left (by omega : 2 < 3+count I.problem)]
    rfl
  · intro v
    have bound := Sequence.bound I.problem v
    rw [read_point I p q k outside (by omega : Sequence.num I.problem v < 901 + count I.problem)]
    exact at_source I p q k outside v

theorem column_areas (fine : Chain.Precision I.problem p q L)
    (a : 2*count I.problem+606 ≤ A) (u : 2*count I.problem+605 ≤ 2*k)
    (dev : deviation A k ≤ radius (p+4))
    (ready : ∀ l, (Correct.apex I.problem p q (Con.squeezeOf k) l).Ready) :
    ∃ U : Column.Triangle → Rat, ∀ t ∈ ColumnFaces.faces (Sequence.flags I.problem),
      HullTriangles.Exact (physical I p q k (tail I H k)) t (U t) := by
  classical
  have all (t : Column.Triangle) : ∃ δ : Rat,
      t ∈ ColumnFaces.faces (Sequence.flags I.problem) →
      HullTriangles.Exact (physical I p q k (tail I H k)) t δ := by
    by_cases h : t ∈ ColumnFaces.faces (Sequence.flags I.problem)
    · obtain ⟨δ,pos,eq⟩ := Correct.all_area I.problem (installed I p q k (tail I H k))
        fine a u dev ready t h
      exact ⟨δ,fun _ => ⟨pos,eq⟩⟩
    · exact ⟨0,fun h' => False.elim (h h')⟩
  exact ⟨fun t => (all t).choose,fun t => (all t).choose_spec⟩

theorem rational_areas (fine : Chain.Precision I.problem p q L)
    (a : 2*count I.problem+606 ≤ A) (u : 2*count I.problem+605 ≤ 2*k)
    (dev : deviation A k ≤ radius (p+4))
    (hd : (certificate I H).domain ≤ 2*k)
    (ready : ∀ l, (Correct.apex I.problem p q (Con.squeezeOf k) l).Ready) :
    ∃ U, HullTriangles.Areas (Sequence.flags I.problem) (physical I p q k (tail I H k))
      U (exteriorArea I H k) := by
  obtain ⟨U,cert⟩ := column_areas I p q H k fine a u dev ready
  exact ⟨U,areas I p q H k hd U cert⟩

end
end Bridge.Concrete
