import Std

namespace Bridge.RootMargin

theorem excess {w d E drift score allowed actual : Rat} (hw : 0 < w)
    (over : allowed + w ≤ actual) (hd : 1/32 ≤ d) (hE : E ≤ w)
    (hδ : drift ≤ w/1024)
    (hs : score ≤ (allowed + w/64)*d - (actual-E/4)*d + drift) :
    score < -w/64 := by
  have h₁ : allowed + w/64 + (47/64)*w ≤ actual-E/4 := by grind
  have h₂ := Rat.mul_le_mul_of_nonneg_right h₁ (show 0 ≤ d by grind)
  have h₃ := Rat.mul_le_mul_of_nonneg_right hd (Rat.le_of_lt hw)
  grind

theorem sides {w d E drift score : Rat} {B L : Nat}
    (hw : 0 < w) (over : B < L) (hd : 1/32 ≤ d)
    (hE : E ≤ w/1000000) (hδ : drift ≤ w/1024)
    (hs : score ≤ ((B:Rat)*w + w/64)*d - ((L:Rat)*w-E/4)*d + drift) :
    score < -w/64 := by
  have h : (B:Rat)+1 ≤ (L:Rat) := by exact_mod_cast (show B+1 ≤ L from over)
  have hex := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hw)
  exact excess (allowed := (B:Rat)*w) (actual := (L:Rat)*w)
    hw (by rw [Rat.add_mul,Rat.one_mul] at hex; exact hex)
    hd (by grind) hδ hs

theorem third {w d E drift score ν Δ : Rat}
    (hw : 0 < w) (hΔ : Δ ≤ ν/4) (hν : w ≤ ν/4) (hd : 1/16 ≤ d)
    (hE : E ≤ w/1000000) (hδ : drift ≤ w/1024)
    (hs : score ≤ (Δ+w/64)*d - (ν/2-E/4)*d + drift) :
    score < -w/64 :=
  excess (allowed := Δ) (actual := ν/2) hw (by grind) (by grind) (by grind) hδ hs

theorem third_first {w d E score ν Δ κ₀ rest : Rat}
    (hw : 0 < w) (hΔ : Δ ≤ ν/2^500) (hν : w ≤ ν/2^500) (hd : 1/16 ≤ d)
    (hE : E ≤ w/1000000) (mass : ν/2-E/4 ≤ κ₀) (others : 0 ≤ rest)
    (hs : score ≤ (Δ+w/64)*d - (κ₀*d + rest)) :
    score < -w/64 := by
  have positive : (0 : Rat) < 2^500 := by decide +kernel
  have divided : 0 < ν/2^500 := by grind only
  have νpos : 0 ≤ ν := by
    have m := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt divided) (Rat.le_of_lt positive)
    simpa only [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt positive)] using m
  have unit : (1:Rat)/2^500 ≤ 1/4 := by decide +kernel
  have sm := Rat.mul_le_mul_of_nonneg_left unit νpos
  have low : ν/2^500 ≤ ν/4 := by
    simp only [Rat.div_def, Rat.one_mul] at sm ⊢
    exact sm
  have p := Rat.mul_le_mul_of_nonneg_right mass (show 0 ≤ d by grind)
  exact third (drift := 0) hw (Rat.le_trans hΔ low) (Rat.le_trans hν low) hd hE
    (by grind) (by grind)

theorem projection_lower {α : Type} (xs : List α) (κ proj : α → Rat) (d δ : Rat)
    (pos : ∀ i ∈ xs, 0 ≤ κ i) (close : ∀ i ∈ xs, d - δ ≤ proj i) :
    (xs.map κ).sum * (d - δ) ≤ (xs.map fun i => κ i * proj i).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have head := Rat.mul_le_mul_of_nonneg_left (close i (by simp)) (pos i (by simp))
    have tail := ih (fun j hj => pos j (by simp [hj])) (fun j hj => close j (by simp [hj]))
    simp only [List.map_cons,List.sum_cons,Rat.add_mul]
    grind only

private theorem square (r : Rat) : 0 ≤ r*r := by
  by_cases h : 0 ≤ r
  · exact Rat.mul_nonneg h h
  · have n : 0 ≤ -r := by grind
    have hn := Rat.mul_nonneg n n
    grind only

theorem axis {x y u v ε d : Rat} (he : 0 ≤ ε)
    (length : x*x + y*y ≤ 256) (near : u*u + v*v ≤ ε*ε) :
    d - 16*ε ≤ d + x*u + y*v := by
  have gap := square (x*v-y*u)
  have n : 0 ≤ u*u + v*v := by
    have := square u
    have := square v
    grind only
  have bound := Rat.mul_le_mul_of_nonneg_right length n
  have estimate : (x*u+y*v)*(x*u+y*v) ≤ 256*(ε*ε) := by grind only
  apply Classical.byContradiction
  intro fail
  have a : 0 < -(x*u+y*v)-16*ε := by grind
  have b : 0 < -(x*u+y*v)+16*ε := by grind
  have c := Rat.mul_pos a b
  grind only

theorem aggregate {α : Type} (xs : List α) (κ proj : α → Rat)
    {d ε ν w allowed actual E score : Rat} (hd : 0 ≤ d) (he : 0 ≤ ε)
    (pos : ∀ i ∈ xs, 0 ≤ κ i) (close : ∀ i ∈ xs, d - 16*ε ≤ proj i)
    (mass : actual-E/4 ≤ (xs.map κ).sum) (cap : (xs.map κ).sum ≤ 3*ν)
    (hs : score ≤ (allowed+w/64)*d - (xs.map fun i => κ i * proj i).sum) :
    score ≤ (allowed+w/64)*d - (actual-E/4)*d + 48*ν*ε := by
  have low := projection_lower xs κ proj d (16*ε) pos close
  have main := Rat.mul_le_mul_of_nonneg_right mass hd
  have err := Rat.mul_le_mul_of_nonneg_right cap he
  grind only

end Bridge.RootMargin
