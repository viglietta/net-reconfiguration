import ConvexUnfolding.Polyhedron.DyadicBounds

namespace Bridge.CrossMargin

open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.CircuitBounds

variable {ν T h j D B₀ B₁ B₂ K E : Rat}

def shift (ν T h j D B₀ B₁ B₂ : Rat) : Rat :=
  h * (ν / T) * (B₀ + B₁ + B₂) + j * (ν / T) * D

private theorem abs_box (x : Rat) : Bounded x x.abs := by
  by_cases pos : 0 ≤ x
  · rw [Rat.abs_of_nonneg pos]
    exact bounded_self x pos
  · rw [← Rat.abs_neg, Rat.abs_of_nonneg (show 0 ≤ -x by grind)]
    unfold Bounded
    grind

private theorem abs_le_of_box {x y : Rat} (b : Bounded x y) : x.abs ≤ y := by
  by_cases pos : 0 ≤ x
  · rw [Rat.abs_of_nonneg pos]
    exact b.2
  · rw [← Rat.abs_neg, Rat.abs_of_nonneg (show 0 ≤ -x by grind)]
    have := b.1
    grind

private theorem nonnegative_rate (hv : 0 ≤ ν) (ht : 0 < T) : 0 ≤ ν / T := by
  have nonneg := Rat.mul_nonneg hv (Rat.le_of_lt (inverse_positive T ht))
  simpa only [Rat.div_def, Rat.one_mul] using nonneg

private theorem rotation (hv : 0 ≤ ν) (ht : 0 < T) (hj : j.abs ≤ h) :
    Bounded (j * (ν / T) * D) (h * (ν / T) * D.abs) :=
  bounded_mul _ _ _ _ (bounded_mul _ _ _ _
    (bounded_mono _ _ _ (abs_box j) hj)
    (bounded_self _ (nonnegative_rate hv ht))) (abs_box D)

theorem absorbed (hv : 0 ≤ ν) (hj : j.abs ≤ h) (ht : h+1 ≤ T)
    (hk : ν * (D.abs + (B₀.abs + B₁.abs + B₂.abs)) ≤ K) :
    (shift ν T h j D B₀ B₁ B₂).abs ≤ K * (1-1/T) := by
  have hh := Rat.le_trans Rat.abs_nonneg hj
  have tp : 0 < T := by grind
  have base := bounded_add _ _ _ _ (bounded_add _ _ _ _ (abs_box B₀) (abs_box B₁))
    (abs_box B₂)
  have paid := bounded_scale _ _ _ (Rat.mul_nonneg hh (nonnegative_rate hv tp)) base
  have change := bounded_add _ _ _ _ paid (rotation (D := D) hv tp hj)
  have kpos := Rat.le_trans (Rat.mul_nonneg hv
    (bounded_nonnegative _ _ (bounded_add _ _ _ _ (abs_box D) base))) hk
  apply Rat.le_trans (abs_le_of_box change)
  apply Rat.le_of_mul_le_mul_right _ tp
  have mul := Rat.mul_le_mul_of_nonneg_left hk hh
  have gap := Rat.mul_le_mul_of_nonneg_right ht kpos
  have tn : T ≠ 0 := by grind
  have d1 := Rat.div_mul_cancel (a := ν) tn
  have d2 := Rat.div_mul_cancel (a := 1) tn
  have collect (a b c d t : Rat) : (a*b*c + a*b*d)*t = a*((b*t)*(d+c)) := by grind
  have subtract (a b : Rat) : (1-a)*b = b-a*b := by grind
  rw [collect, d1, Rat.mul_assoc K, subtract, d2]
  exact Rat.le_trans mul (by grind)

theorem balanced (hv : 0 ≤ ν) (ht : 0 < T) (hj : j.abs ≤ h)
    (eq : B₀+B₁+B₂ = D.abs) : 0 ≤ shift ν T h j D B₀ B₁ B₂ := by
  have low := (rotation (D := D) hv ht hj).1
  rw [shift, eq]
  grind

private theorem dyadic_gap : 7 * radius 40000 ≤ radius 1997 / 4 := by
  have compare := radius_mono 2002 40000 (by decide)
  have h1 := radius_successor 1997
  have h2 := radius_successor 1998
  have h3 := radius_successor 1999
  have h4 := radius_successor 2000
  have h5 := radius_successor 2001
  have := radius_pos 1997
  grind

private theorem moment {n L : Nat} (upper : T ≤ power n) (space : n+1397 ≤ L) :
    radius 600 * T ≤ radius 1997 * power L := by
  have tiny : radius 1997 * power 1397 = radius 600 := by
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_right _ (power_pos 600)
      rw [Rat.mul_assoc, ← power_add, radius_power, radius_power]
      exact Rat.le_refl
    · apply Rat.le_of_mul_le_mul_right _ (power_pos 600)
      rw [Rat.mul_assoc, ← power_add, radius_power, radius_power]
      exact Rat.le_refl
  have large := Rat.mul_le_mul_of_nonneg_left (power_mono (1397+n) L (by omega))
    (radius_nonneg 1997)
  rw [power_add, ← Rat.mul_assoc, tiny] at large
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left upper (radius_nonneg 600)) large

theorem residual {n L : Nat} (pos : 0 < T) (upper : T ≤ power n) (space : n+1397 ≤ L)
    (hE : E ≤ radius 600 / (1000000*T*power L)) :
    7 * radius 40000 / (T*T) + 1984*E < radius 1997 / (2*(T*T)) := by
  have hp := power_pos L
  have p := Rat.mul_pos (Rat.mul_pos (by decide : (0:Rat)<1000000) pos) hp
  have scaled := Rat.mul_le_mul_of_nonneg_right hE (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (by grind)] at scaled
  have prod := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right scaled (Rat.le_of_lt pos))
    (moment upper space)
  have mass : 1000000 * E * (T*T) ≤ radius 1997 := by
    apply Rat.le_of_mul_le_mul_right _ hp
    grind
  have t2 := Rat.mul_pos pos pos
  have twice := Rat.mul_pos (by decide : (0:Rat)<2) t2
  have d1 := Rat.div_mul_cancel (a := 7 * radius 40000) (b := T*T) (by grind)
  have d2 := Rat.div_mul_cancel (a := radius 1997) (b := 2*(T*T)) (by grind)
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt twice)
  have active := dyadic_gap
  have gap := radius_pos 1997
  grind

theorem positive {n L : Nat} {nominal actual : Rat}
    (hv : 0 ≤ ν) (hj : j.abs ≤ h) (ht : h+1 ≤ T)
    (row : ν * (D.abs + (B₀.abs + B₁.abs + B₂.abs)) ≤ K ∨
      (K = 0 ∧ B₀+B₁+B₂ = D.abs))
    (upper : T ≤ power n) (space : n+1397 ≤ L)
    (hE : E ≤ radius 600 / (1000000*T*power L))
    (reserve : radius 1997 / (T*T) + K*(1-1/T) ≤ nominal)
    (error : nominal + shift ν T h j D B₀ B₁ B₂ ≤
      actual + (7 * radius 40000 / (T*T) + 1984*E)) :
    radius 1997 / (2*(T*T)) < actual := by
  have hh := Rat.le_trans Rat.abs_nonneg hj
  have pos : 0 < T := by grind
  have cost : -(K*(1-1/T)) ≤ shift ν T h j D B₀ B₁ B₂ := by
    rcases row with big | ⟨rfl, eq⟩
    · exact (bounded_mono _ _ _ (abs_box _) (absorbed hv hj ht big)).1
    · rw [Rat.zero_mul, Rat.neg_zero]
      exact balanced hv pos hj eq
  have remain := residual pos upper space hE
  have half : radius 1997 / (T*T) = 2 * (radius 1997 / (2*(T*T))) := by
    have sq := Rat.mul_pos pos pos
    have twice := Rat.mul_pos (by decide : (0:Rat)<2) sq
    have d1 := Rat.div_mul_cancel (a := radius 1997) (b := T*T) (by grind)
    have d2 := Rat.div_mul_cancel (a := radius 1997) (b := 2*(T*T)) (by grind)
    grind
  rw [half] at reserve
  grind

end Bridge.CrossMargin
