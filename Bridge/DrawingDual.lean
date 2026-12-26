import Bridge.Drawing

namespace Bridge.Drawing

def Avoids (x y z w : Rat) : Prop :=
  ∀ a b : Rat, 0 ≤ a → 0 ≤ b → 0 < a+b → a*x+b*z < 0 ∨ a*y+b*w < 0

def Dual (x y z w : Rat) : Prop :=
  ∃ u v : Rat, 0 < u ∧ 0 < v ∧ u*x+v*y < 0 ∧ u*z+v*w < 0

variable {x y z w : Rat}

private theorem enough (hx : x < 0) (y : Rat) :
    ∃ u : Rat, 0 < u ∧ ∀ t, u ≤ t → t*x + y < 0 := by
  let a := (y+1)/(-x)
  have q : a*(-x) = y+1 := Rat.div_mul_cancel (Rat.ne_of_gt (show 0 < -x by grind only))
  have e : ∃ u : Rat, 0 < u ∧ a ≤ u := by
    by_cases h : 0 < a
    · exact ⟨a,h,Rat.le_refl⟩
    · exact ⟨1,by grind only,by grind only⟩
  obtain ⟨u,hu,hau⟩ := e
  refine ⟨u,hu,fun t ht => ?_⟩
  have v := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hau ht) (show 0 ≤ -x by grind only)
  grind only

private theorem vertical (hx : x < 0) (hz : z < 0) : Dual x y z w := by
  obtain ⟨a,ha,h1⟩ := enough hx y
  obtain ⟨b,hb,h2⟩ := enough hz w
  have u := h1 (a+b) (by grind only)
  have v := h2 (a+b) (by grind only)
  exact ⟨a+b,1,by grind only,by grind only,by grind only,by grind only⟩

theorem Dual.swap (h : Dual x y z w) : Dual z w x y := by
  obtain ⟨u,v,hu,hv,a,b⟩ := h
  exact ⟨u,v,hu,hv,b,a⟩

theorem Dual.transpose (h : Dual x y z w) : Dual y x w z := by
  obtain ⟨u,v,hu,hv,a,b⟩ := h
  exact ⟨v,u,hv,hu,by grind only,by grind only⟩

private theorem crossed (h : Avoids x y z w) (hx : x < 0) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : w < 0) :
    Dual x y z w := by
  have e := h (-w) y (by grind only) hy (by grind only)
  have d : -(w*x) + y*z < 0 := by grind only
  exact ⟨y-w,z-x,by grind only,by grind only,by grind only,by grind only⟩

theorem Avoids.separate (h : Avoids x y z w) : Dual x y z w := by
  have a := h 1 0 (by decide) (by decide) (by grind only)
  have b := h 0 1 (by decide) (by decide) (by grind only)
  by_cases hx : x < 0
  · by_cases hz : z < 0
    · exact vertical hx hz
    · by_cases hy : y < 0
      · exact (vertical hy (show w < 0 by grind only)).transpose
      · exact crossed h hx (by grind only) (by grind only) (by grind only)
  · by_cases hw : w < 0
    · exact (vertical (show y < 0 by grind only) hw).transpose
    · have flip : Avoids z w x y := by
        intro r s hr hs pos
        have := h s r hs hr (by grind only)
        grind only
      exact (crossed flip (by grind only) (by grind only) (by grind only) (by grind only)).swap

end Bridge.Drawing
