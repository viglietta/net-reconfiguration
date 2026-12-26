import Bridge.SourceLines

namespace Bridge.Correct
open SingleCut Padded ConvexUnfolding SectionC
open SourceReferenceGradients SourceSlopeOrder SourceReferenceCurvature
open SourcePlacement SourceCurvatureCycle DyadicBounds
open Chain Chain.Patch Lean.Grind
set_option maxHeartbeats 500000
noncomputable section

theorem curvature_formula {a x : Sample} {cs : List Sample}
    (ord : YOrder a (x::cs)) :
    let g := through a x
    let h := through x (cs.headD (0,0))
    curvatureAt a x cs = (h.m-g.m)*(2*(g.c+h.c)) := by
  intro g h
  have xp := yorder_positive x cs ord.2
  have ne : x.1 ≠ (cs.headD (0,0)).1 := by
    cases cs with
    | nil => exact Rat.ne_of_gt xp
    | cons _ _ => exact Rat.ne_of_gt ord.2.1
  have left : g.m*x.1 + g.c = x.2 := (incidence a x (Rat.ne_of_gt ord.1)).2
  have right : h.m*x.1 + h.c = x.2 := (incidence x _ ne).1
  have id : (h.m-g.m)*x.1 = g.c-h.c := by grind only
  have eq : (edgeGradient a x).1 = -2*g.c := by simp only [g,through]; grind only
  have eq' : (firstGradient x cs).1 = -2*h.c := by
    unfold h
    cases cs with
    | nil => rw [List.headD_nil,terminal]; simp [firstGradient,terminalGradient,base]
    | cons z cs =>
      change (edgeGradient x z).1 = -2*(through x z).c
      unfold through; grind only
  rw [curvatureAt_firstGradient _ _ _ ord,eq,eq']
  have e : (-2*g.c)*(-2*g.c) - (-2*h.c)*(-2*h.c) =
      (h.m-g.m)*(2*(g.c+h.c))*(2*x.1) := by
    rw [show (h.m-g.m)*(2*(g.c+h.c))*(2*x.1) =
      (h.m-g.m)*x.1*(4*(g.c+h.c)) by grind only,id]
    grind only
  rw [e,Rat.mul_div_cancel (Rat.ne_of_gt (show 0 < 2*x.1 by grind only))]

structure Joint (N : Nat) (g h : Line) (x : Sample) : Prop where
  left : Small g
  right : Small h
  first : g.m*x.1+g.c = x.2
  second : h.m*x.1+h.c = x.2
  box : Roof.zone x
  gap : radius (2*N+603) ≤ h.m-g.m

variable {ι : Type} (d : Problem ι) {p q L : Nat}

theorem joint_bound (fine : Precision d p q L) {v : Point d} (mem : v ∈ column d)
    {a x : Sample} {cs : List Sample} (e : window d p q v = a::x::cs) :
    Joint (count d) (through a x) (through x (cs.headD (0,0))) x := by
  obtain ⟨u,w,l,k,_,ord,curv⟩ := read d fine v mem
  rw [e,List.cons.injEq,List.cons.injEq] at k
  obtain ⟨rfl,rfl,rfl⟩ := k
  have hz := Roof.column_zone d fine mem
  have sx : source d p q v = x := by rw [source,e]; rfl
  rw [sx] at hz
  have keep := Roof.unchanged d fine v mem
  rw [e] at keep
  have prev := before_line d (p:=p) (q:=q) ord.1 hz
    (keep _ (by cases cs <;> simp [regular,Stars.plain,Stars.terminal]))
  have next := after_line d (p:=p) (q:=q) ord.2 hz
    (fun z tail h => keep _ (by rw [h]; simp [regular,Stars.plain]))
  have ne : x.1 ≠ (cs.headD (0,0)).1 := by
    cases cs with
    | nil => exact Rat.ne_of_gt (yorder_positive x [] ord.2)
    | cons _ _ => exact Rat.ne_of_gt ord.2.1
  refine ⟨prev,next,(incidence _ _ (Rat.ne_of_gt ord.1)).2,(incidence _ _ ne).1,hz,?_⟩
  let g := through a x
  let h := through x (cs.headD (0,0))
  have bound := mass_lower d fine v mem
  rw [← curv,curvature_formula ord] at bound
  have lo : radius (2*count d+603) ≤ unit d/8 := by
    rw [show 2*count d+603 = (2*count d+600)+3 by omega,radius_plus,
      show radius 3 = 1/8 by decide +kernel]
    have := Cuts.unit_lower fine.two
    grind only
  have a1 : 0 ≤ g.c ∧ g.c ≤ 1/4 := prev.intercept
  have b1 : 0 ≤ h.c ∧ h.c ≤ 1/4 := next.intercept
  have mul : unit d/8 ≤ (h.m-g.m)*(2*(g.c+h.c)) := bound
  change _ ≤ h.m-g.m
  have pos := radius_pos (2*count d+603)
  apply Classical.byContradiction
  intro bad
  have m := Rat.mul_le_mul_of_nonneg_right (show h.m-g.m ≤ radius (2*count d+603) by grind only)
    (show 0 ≤ 2*(g.c+h.c) by grind only)
  have b := Rat.mul_le_mul_of_nonneg_left (show 2*(g.c+h.c) ≤ 1 by grind only) (Rat.le_of_lt pos)
  have yes : 2*(g.c+h.c) = 1 := by
    by_cases t : 2*(g.c+h.c) < 1
    · have := Rat.mul_lt_mul_of_pos_left t pos
      grind only
    grind only
  rw [yes] at mul
  grind only

end
end Bridge.Correct
