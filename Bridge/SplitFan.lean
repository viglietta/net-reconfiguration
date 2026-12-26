import Bridge.StableJoint

namespace Bridge.Correct
open SingleCut Padded ConvexUnfolding SectionC RationalArea SpatialDevelopmentCertificate
open SourceReferenceGradients SourcePlacement SourceCurvatureCycle DyadicBounds
open Chain Chain.Patch SectionI GuardErrors
noncomputable section
set_option maxHeartbeats 450000

structure Fan (prev curr : Q3) (δ : Rat) : Prop where
  pos : 0 < δ
  left : AreaCertificate ⟨origin,curr,prev⟩ δ
  right : AreaCertificate ⟨port,curr,prev⟩ δ
  ordered : curr.y < prev.y

private theorem lineFan {k : Nat} {g : Line} {prev curr : Q3} (hg : Small g)
    (u : prev = g.atY (Con.squeezeOf k) prev.y)
    (v : curr = g.atY (Con.squeezeOf k) curr.y) (lt : curr.y < prev.y) :
    Fan prev curr (LineCorrection.fanArea (Con.squeezeOf k) g.m g.c curr.y prev.y) := by
  obtain ⟨pos,left,right⟩ := LineCorrection.fans _ _ _ _ _ (hg.ready k) lt
  refine ⟨pos,?_,?_,lt⟩
  · rw [u,v]; exact left
  · rw [u,v]; exact right

variable {ι : Type} (d : Problem ι) {p q L A k : Nat}
  (fine : Precision d p q L) (a : 2*count d+606 ≤ A) (u : 2*count d+605 ≤ 2*k)
  (dev : deviation A k ≤ radius (p+4))

include fine a u in
theorem ordinate_error {v : Point d} (mem : v ∈ column d) :
    SectionC.CircuitBounds.Bounded
      ((spine d p q (Con.squeezeOf k) v).y - ordinate d p v) (deviation A k) := by
  have b := (spine_bound d fine a u mem).2.1
  change SectionC.CircuitBounds.Bounded
    ((spine d p q (Con.squeezeOf k) v).y - (source d p q v).1) (deviation A k) at b
  rw [on_line d fine v mem] at b
  exact b

include fine a u dev in
theorem adjacent_order {v w : Point d} {pre post : List (Point d)}
    (e : column d = pre ++ v::w::post) :
    (spine d p q (Con.squeezeOf k) w).y < (spine d p q (Con.squeezeOf k) v).y := by
  have i := idx d pre _ v e
  have j := idx d (pre++[v]) post w (by simpa using e)
  have gap : ordinate d p v - ordinate d p w = radius p := by
    rw [ordinate,ordinate,i,j,List.length_append,List.length_singleton,Rat.natCast_add,Rat.natCast_ofNat]
    grind only
  have mv : v ∈ column d := by rw [e]; simp
  have mw : w ∈ column d := by rw [e]; simp
  obtain ⟨lo,_⟩ := ordinate_error d fine a u mv
  obtain ⟨_,hi⟩ := ordinate_error d fine a u mw
  rw [radius_plus,show radius 4 = 1/16 by decide +kernel] at dev
  have pow := radius_pos p
  grind only

include fine a u dev in
theorem adjacent_fan {v w : Point d} {pre post : List (Point d)}
    (e : column d = pre ++ v::w::post) :
    let s := Con.squeezeOf k
    Fan (spine d p q s v) (spine d p q s w)
      (link s (source d p q v) (source d p q w) (spine d p q s v) (spine d p q s w)) := by
  have mv : v ∈ column d := by rw [e]; simp
  have mw : w ∈ column d := by rw [e]; simp
  have next : window d p q w = (window d p q v).drop 1 := by
    rw [window,window,List.drop_drop,idx d pre _ v e,idx d (pre++[v]) post w (by simpa using e),
      List.length_append,List.length_singleton]
  obtain ⟨g,x,cs,h,_⟩ := read d fine v mv
  obtain ⟨x',y,tail,l,_⟩ := read d fine w mw
  rw [next,h,List.drop_succ_cons,List.drop_zero,List.cons.injEq] at l
  obtain ⟨rfl,rfl⟩ := l
  have j := joint_bound d fine mv h
  have sx : source d p q v = x := by rw [source,h]; rfl
  have sy : source d p q w = y := by rw [source,next,h]; rfl
  dsimp only
  rw [sx,sy]
  apply lineFan j.right _ _ (adjacent_order d fine a u dev e)
  · rw [spine,h]; exact j.meets u
  · rw [spine,next,h]; rfl

include fine a u dev in
theorem split_fan (l : ι × Bool) :
    let D := apex d p q (Con.squeezeOf k) l
    0 < D.area ∧ AreaCertificate D.parent D.area ∧
      (spine d p q (Con.squeezeOf k) (.Q l)).y < (spine d p q (Con.squeezeOf k) (.P l)).y := by
  obtain ⟨_,_,pair⟩ := pair_in_column d l
  have f := adjacent_fan d fine a u dev pair
  exact ⟨f.pos,f.left,f.ordered⟩

end
end Bridge.Correct
