import Bridge.DrawingDual

namespace Bridge.Drawing
open ConvexUnfolding TriangleSemantics PlaneRigidity RationalDevelopmentCertificate
open SectionI.PropW SectionI.Strong SectionI.Strong.ClosedContact
noncomputable section
set_option maxHeartbeats 520000

private def X (s : Triangle Rat) (p : Point Rat) := orient s.c s.a p / orient s.a s.b s.c
private def Y (s : Triangle Rat) (p : Point Rat) := orient s.a s.b p / orient s.a s.b s.c

variable {s t : Triangle Rat} {g : Fin 3 → Bool}

private theorem only (b : g 1 = false) (c : g 2 = false)
    {p : Point Rat} (h : InHull s g p) : p = s.a := by
  obtain ⟨x,y,z,_,_,_,sum,e,mark⟩ := h
  have y0 : y = 0 := mark 1 b
  have z0 : z = 0 := mark 2 c
  have x1 : x = 1 := by grind only
  rw [e,x1,y0,z0]
  apply Prod.ext <;> simp only [combination] <;> grind

private theorem weight {x y : Rat} (pos : 0 < x+y)
    {p : Point Rat} (e : p = combination t (1-x-y) x y) (nd : Nondegenerate t) :
    p ≠ t.a := by
  intro h
  have a := orient_ab_combination t (1-x-y) x y (by grind only)
  have b := orient_ca_combination t (1-x-y) x y (by grind only)
  rw [←e,h,show orient t.a t.b t.a = 0 by unfold orient; grind] at a
  rw [←e,h,show orient t.c t.a t.a = 0 by unfold orient; grind] at b
  unfold Nondegenerate at nd
  have h₁ := (Rat.mul_eq_zero.mp a.symm).resolve_right nd
  have h₂ := (Rat.mul_eq_zero.mp b.symm).resolve_right nd
  grind only

private theorem combine (common : t.a = s.a) (a b r : Rat) :
    let p := combination t (1-r*a-r*b) (r*a) (r*b)
    X s p = r*(a*X s t.b+b*X s t.c) ∧ Y s p = r*(a*Y s t.b+b*Y s t.c) := by
  dsimp only [X,Y]
  have sum : 1-r*a-r*b+r*a+r*b = 1 := by grind only
  rw [orient_combination _ _ _ _ _ _ sum,orient_combination _ _ _ _ _ _ sum,common,
    show orient s.c s.a s.a = 0 by unfold orient; grind,
    show orient s.a s.b s.a = 0 by unfold orient; grind]
  simp only [Rat.div_def]
  constructor <;> grind only

private theorem no_intersection (common : t.a = s.a) (ns : Nondegenerate s) (nt : Nondegenerate t)
    (b : g 1 = false) (c : g 2 = false) (contact : ContactGlued s t g) :
    Avoids (X s t.b) (Y s t.b) (X s t.c) (Y s t.c) := by
  intro α β ha hb hp
  let x := α*X s t.b + β*X s t.c
  let y := α*Y s t.b + β*Y s t.c
  change x < 0 ∨ y < 0
  apply Classical.byContradiction
  intro bad
  have hx : 0 ≤ x := by grind only
  have hy : 0 ≤ y := by grind only
  let r := (α+β+x+y)⁻¹
  have n : 0 < α+β+x+y := by grind only
  have pos : 0 < r := Rat.inv_pos.mpr n
  have sum : r*(α+β+x+y) = 1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt n)
  have l := Rat.mul_nonneg (Rat.le_of_lt pos) ha
  have h := Rat.mul_nonneg (Rat.le_of_lt pos) hb
  have u := Rat.mul_nonneg (Rat.le_of_lt pos) hx
  have v := Rat.mul_nonneg (Rat.le_of_lt pos) hy
  let p := combination t (1-r*α-r*β) (r*α) (r*β)
  have ct : Closed t p := ⟨_,_,_,by grind only,l,h,by grind only,rfl⟩
  have near : X s p = r*x ∧ Y s p = r*y := combine common α β r
  have cs : Closed s p := by
    have f := barycentric_sum s p ns
    change _ + X s p + Y s p = 1 at f
    exact ⟨_,_,_,by grind only,by rw [near.1];exact u,by rw [near.2];exact v,
      f,barycentric_reconstruction s p ns⟩
  have diff : p ≠ t.a := weight (x := r*α) (y := r*β)
    (by have := Rat.mul_pos pos hp; grind only) rfl nt
  exact diff ((only b c (contact p cs ct)).trans common.symm)

private def axis (s : Triangle Rat) (u v : Rat) : Point Rat :=
  ((u*(s.c.1-s.a.1)-v*(s.b.1-s.a.1)) / orient s.a s.b s.c,
   (u*(s.c.2-s.a.2)-v*(s.b.2-s.a.2)) / orient s.a s.b s.c)

private theorem eval (s : Triangle Rat) (u v : Rat) (p : Point Rat) :
    side (axis s u v) s.a p = -(u*X s p + v*Y s p) := by
  simp only [side,det,sub,axis,X,Y,orient,Rat.div_def]
  grind only

private theorem first (ns : Nondegenerate s) (u v : Rat) :
    side (axis s u v) s.a s.b = -u ∧ side (axis s u v) s.a s.c = -v := by
  have eq : orient s.c s.a s.b = orient s.a s.b s.c := by unfold orient; grind
  have one : orient s.a s.b s.c / orient s.a s.b s.c = 1 := by
    rw [Rat.div_def,Rat.mul_inv_cancel _ ns]
  rw [eval,eval]
  simp only [X,Y,eq,one,show orient s.a s.b s.b = 0 by unfold orient; grind,
    show orient s.c s.a s.c = 0 by unfold orient; grind]
  simp only [Rat.div_def]
  constructor <;> grind only

theorem corner_pair (common : t.a = s.a) (ns : Nondegenerate s) (nt : Nondegenerate t)
    (a : g 0 = true) (b : g 1 = false) (c : g 2 = false) (contact : ContactGlued s t g) :
    Opening.PairTest s t g := by
  obtain ⟨u,v,hu,hv,l,r⟩ := (no_intersection common ns nt b c contact).separate
  obtain ⟨hx,hy⟩ := first ns u v
  have center : side (axis s u v) s.a s.a = 0 := by unfold side det sub; grind
  have pos : 0 < side (axis s u v) s.a t.b := by rw [eval]; grind only
  have pos' : 0 < side (axis s u v) s.a t.c := by rw [eval]; grind only
  refine ⟨axis s u v,s.a,?_,?_,?_⟩
  · intro e
    rw [e] at pos
    simp [side,det] at pos
    grind only
  · intro k
    rcases fin3_cases k with rfl|rfl|rfl
    · exact .inl center
    · exact .inr (.inl (show 0 < -side (axis s u v) s.a s.b by grind only))
    · exact .inr (.inl (show 0 < -side (axis s u v) s.a s.c by grind only))
  · intro k
    rcases fin3_cases k with rfl|rfl|rfl
    · exact .inr ⟨by change side _ _ t.a = _;rw [common,center],0,a,common.symm⟩
    · exact .inl (.inl pos)
    · exact .inl (.inl pos')

end
end Bridge.Drawing
