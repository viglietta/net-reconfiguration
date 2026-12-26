import Bridge.FanLimits

namespace Bridge.Correct
open SingleCut Plan Padded ConvexUnfolding SectionC RationalArea SpatialDevelopmentCertificate
open SourceReferenceGradients SourcePlacement SourceCurvatureCycle DyadicBounds
open Chain Chain.Patch SectionI GuardErrors ColumnStars
noncomputable section
set_option maxHeartbeats 480000

def Sized (p q r : Q3) : Prop := ∃ δ : Rat, 0 < δ ∧ δ*δ = Val.tri p q r

def HasArea (P : Nat → Q3) (t : Column.Triangle) := Sized (P t.1) (P t.2.1) (P t.2.2)

theorem Fan.rat_right {prev curr : Q3} {δ : Rat} (f : Fan prev curr δ) :
    Sized port prev curr :=
  ⟨δ,f.pos,f.right.2.trans (Val.tri_swap23 port curr prev).symm⟩

theorem Fan.rat_left {prev curr : Q3} {δ : Rat} (f : Fan prev curr δ) :
    Sized prev origin curr :=
  ⟨δ,f.pos,f.left.2.trans ((Val.tri_swap12 origin prev curr).trans
    (Val.tri_swap23 origin curr prev)).symm⟩

private theorem child {D : Apex.Input} (ready : D.Ready) (i : Fin 3) :
    Sized (D.child i).a (D.child i).b (D.child i).c := by
  obtain ⟨pos,_,eq⟩ := ready.certificates i
  exact ⟨_,pos,eq⟩

variable {ι : Type} (d : Problem ι) {p q L A k : Nat}

private theorem split_index (l : ι × Bool) :
    Sequence.num d (.Y l) = Sequence.num d (.Q l) + 1 := by
  obtain ⟨pre,post,e⟩ := pair_in_column d l
  let before := Vertex.left :: Vertex.right :: (pre.flatMap (emit d) ++ [.P l])
  have full : Sequence.names d = before ++ .Q l::.Y l::(post.flatMap (emit d)) := by
    rw [Sequence.names,← (schedule d).2,e,List.flatMap_append]
    simp [before,emit]
  have hl : before.length < (Sequence.names d).length := by simp [full]
  have hr : before.length+1 < (Sequence.names d).length := by simp [full]
  have a := Sequence.onto d _ hl
  have b := Sequence.onto d _ hr
  rw [show (Sequence.names d)[before.length] = .Q l by simp [full]] at a
  rw [show (Sequence.names d)[before.length+1] = .Y l by simp [full]] at b
  have low : 2 ≤ before.length := by simp [before]
  simp only [Sequence.num,a,b,ite_eq_right (by omega : ¬before.length < 2),
    ite_eq_right (by omega : ¬before.length + 1 < 2)]

private theorem split_pair {pre post : List (Point d)} {v w : Point d}
    (e : column d = pre ++ v::w::post) (split : mark d w = true) :
    ∃ l, v = .P l ∧ w = .Q l := by
  cases w <;> try contradiction
  next l =>
    refine ⟨l,?_,rfl⟩
    have i := idx d pre _ v e
    have j := idx d (pre++[v]) post (.Q l) (by simpa using e)
    rw [consecutive,List.length_append,List.length_singleton] at j
    obtain ⟨_,_,t⟩ := pair_in_column d l
    have hv : v ∈ column d := by rw [e]; simp
    have hp : Vertex.P l ∈ column d := by rw [t]; simp
    classical
    have eq : (column d).idxOf v = (column d).idxOf (.P l) := by
      change index d v = index d (.P l)
      omega
    have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
    have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hp)
    exact a.symm.trans ((by simp only [eq] : (column d)[(column d).idxOf v]'(List.idxOf_lt_length_iff.mpr hv)
      = (column d)[(column d).idxOf (.P l)]'(List.idxOf_lt_length_iff.mpr hp)).trans b)

structure Installed (p q k : Nat) (P : Nat → Q3) : Prop where
  left : P 0 = origin
  right : P 1 = port
  root : P 2 = samplePoint (rootY,0)
  atNum : ∀ v, P (Sequence.num d v) = point d p q (Con.squeezeOf k) v

variable {P : Nat → Q3} (installed : Installed d p q k P)
  (fine : Precision d p q L) (a : 2*count d+606 ≤ A) (u : 2*count d+605 ≤ 2*k)
  (dev : deviation A k ≤ radius (p+4))
  (ready : ∀ l, (apex d p q (Con.squeezeOf k) l).Ready)

include installed fine a u dev ready in
theorem block_area {pre post : List (Point d)} {v w : Point d}
    (e : column d = pre ++ v::w::post) (t : Column.Triangle)
    (ht : t ∈ ColumnFaces.block (Sequence.num d v) (Sequence.num d w) (mark d w)) :
    HasArea P t := by
  have fan := adjacent_fan d fine a u dev e
  have mv : v ∈ column d := by rw [e]; simp
  have mw : w ∈ column d := by rw [e]; simp
  by_cases split : mark d w = true
  · obtain ⟨l,rfl,rfl⟩ := split_pair d e split
    simp only [ColumnFaces.block,split,ite_true,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · rw [HasArea,installed.right,installed.atNum,installed.atNum,on_column _ _ _ _ _ mv,
        on_column _ _ _ _ _ mw]
      exact fan.rat_right
    · rw [HasArea,installed.left,installed.atNum,←split_index,installed.atNum]
      exact child (ready l) 1
    · rw [HasArea,installed.left,installed.atNum,←split_index,installed.atNum]
      exact child (ready l) 2
    · rw [HasArea,installed.atNum,installed.atNum,←split_index,installed.atNum]
      exact child (ready l) 0
  · simp only [ColumnFaces.block,ite_eq_right split,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · rw [HasArea,installed.right,installed.atNum,installed.atNum,on_column _ _ _ _ _ mv,
        on_column _ _ _ _ _ mw]
      exact fan.rat_right
    · rw [HasArea,installed.left,installed.atNum,installed.atNum,on_column _ _ _ _ _ mv,
        on_column _ _ _ _ _ mw]
      exact fan.rat_left

end
end Bridge.Correct
