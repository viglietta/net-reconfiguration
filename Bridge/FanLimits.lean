import Bridge.SplitFan

namespace Bridge.Correct
open SingleCut Padded ConvexUnfolding SectionC RationalArea SpatialDevelopmentCertificate
open SourceReferenceGradients SourcePlacement SourceCurvatureCycle DyadicBounds
open Chain Chain.Patch SectionI GuardErrors
noncomputable section
set_option maxHeartbeats 450000

variable {ι : Type} (d : Problem ι) {p q L A k : Nat}
  (fine : Precision d p q L) (a : 2*count d+606 ≤ A) (u : 2*count d+605 ≤ 2*k)
  (dev : deviation A k ≤ radius (p+4))

include fine a u dev in
theorem vertical_limits {v : Point d} (mem : v ∈ column d) :
    0 < (spine d p q (Con.squeezeOf k) v).y ∧ (spine d p q (Con.squeezeOf k) v).y < rootY := by
  obtain ⟨lo,hi⟩ := ordinate_error d fine a u mem
  obtain ⟨l,h,_⟩ := Roof.column_zone d fine mem
  rw [on_line d fine v mem] at l h
  have w : deviation A k ≤ radius 1000 := Rat.le_trans dev (radius_mono _ _ (by
    have := fine.fine; omega))
  have x : radius 1000 < centerY/2 ∧ centerY + radius 1000 < rootY := by decide +kernel
  grind only

include fine a u dev in
theorem first_fan {v : Point d} {post : List (Point d)} (e : column d = v::post) :
    ∃ δ, Fan (samplePoint (rootY,0)) (spine d p q (Con.squeezeOf k) v) δ := by
  have mv : v ∈ column d := by rw [e]; simp
  obtain ⟨g,x,cs,h,_⟩ := read d fine v mv
  have eq : (rootY,0) = g := by
    have b := congrArg (fun t : List Sample => t.headD (0,0)) h
    rw [window,idx d [] post v (by simpa using e)] at b
    exact b
  subst g
  have j := joint_bound d fine mv h
  have hi := (vertical_limits d fine a u dev mv).2
  let s := Con.squeezeOf k
  let y := (spine d p q s v).y
  let r := through (rootY,0) x
  have xlt : x.1 < rootY := by
    have := j.box.2.1
    have := fixed_center_bounds.2
    grind only
  have first : r.atY s rootY = samplePoint (rootY,0) := root s x (Rat.ne_of_gt xlt)
  have second : r.atY s y = spine d p q s v := by
    unfold y; rw [spine,h]; rfl
  obtain ⟨pos,left,right⟩ := LineCorrection.fans s r.m r.c y rootY (j.left.ready k) hi
  exact ⟨_,pos,by rw [←first,←second]; exact left,by rw [←first,←second]; exact right,hi⟩

include fine a u dev in
theorem last_fan {v : Point d} {pre : List (Point d)} (e : column d = pre ++ [v]) :
    ∃ δ, 0 < δ ∧ AreaCertificate ⟨origin,port,spine d p q (Con.squeezeOf k) v⟩ δ := by
  have mv : v ∈ column d := by rw [e]; simp
  obtain ⟨g,x,cs,h,len,_⟩ := locate d fine pre [] v e
  have eq : cs = [] := List.length_eq_zero_iff.mp len
  subst cs
  have j := joint_bound d fine mv h
  have hi := (vertical_limits d fine a u dev mv).1
  have on := j.meets u
  have ready := j.right.ready k
  let s := Con.squeezeOf k
  let y := (spine d p q s v).y
  have second : spine d p q s v = (through x (0,0)).atY s y := by
    unfold y; rw [spine,h]; exact on
  simp only [List.headD_nil,terminal,base] at second ready
  obtain ⟨pos,cert⟩ := LineCorrection.bottom s (x.2/x.1) y ready hi
  refine ⟨_,pos,?_⟩
  rw [second]
  exact cert

end
end Bridge.Correct
