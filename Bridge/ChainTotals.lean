import Bridge.ChainWeights

namespace Bridge.Chain
open SingleCut Plan Padded ConvexUnfolding.SectionC
open DyadicBounds
open Lean.Grind
noncomputable section
variable {ι : Type} (d : Problem ι) {p q L : Nat}

structure Precision (p q L : Nat) : Prop where
  two : 2 ≤ d.labels.length
  fine : q+1000+2*count d ≤ p
  scale : L+26+2*count d ≤ q

def error (L : Nat) := unit d / 1000000 * radius L

private theorem rate {b T q L : Nat} (bound : T ≤ 2^b) (scale : L+26+b ≤ q) :
    (T:Rat)*radius q ≤ radius L * radius 26 := by
  have a := Rat.mul_le_mul_of_nonneg_left (radius_mono _ _ scale)
    (show (0:Rat) ≤ T from Rat.natCast_nonneg)
  have bnd : (T:Rat) ≤ power b := by unfold power; exact_mod_cast bound
  have r := Rat.mul_le_mul_of_nonneg_right bnd (radius_nonneg b)
  rw [power_radius] at r
  have u := Rat.mul_le_mul_of_nonneg_left r (radius_nonneg (L+26))
  rw [Rat.mul_one] at u
  rw [radius_plus (L+26),Rat.mul_comm (radius (L+26)),← Rat.mul_assoc,Rat.mul_comm _ (radius (L+26))] at a
  rw [← radius_plus]
  exact Rat.le_trans a u

theorem error_small : error d L ≤ unit d / 1000000 := by
  have w := unit_pos d
  have h := Rat.mul_le_mul_of_nonneg_left (radius_le_one L) (show 0 ≤ unit d / 1000000 by grind)
  rw [Rat.mul_one] at h
  exact h

theorem unit_T : unit d * (T d:Rat) = radius 600 := by
  have h : 0 < T d := LoadScale.positive (M d) (A d) (h d)
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr h))

theorem accumulated (fine : Precision d p q L) :
    9*radius q * radius 600 ≤ error d L/4 ∧
    48*radius 600 * radius q ≤ unit d/1024 := by
  have a := rate (bound_T d fine.two) fine.scale
  have r26 : radius 26 = 1/67108864 := by decide +kernel
  rw [r26] at a
  have up := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt (unit_pos d))
  rw [← Rat.mul_assoc,unit_T] at up
  have le := Rat.mul_le_mul_of_nonneg_left (radius_le_one L) (Rat.le_of_lt (unit_pos d))
  have y := Rat.mul_pos (unit_pos d) (radius_pos L)
  unfold error
  grind

private theorem filtered {V : Type} (xs : List V) (w : V → Nat) (test : V → Prop)
    [DecidablePred test] (f : V → Rat) (a b : Rat)
    (per : ∀ v ∈ xs, test v → a*(w v : Rat) ≤ f v ∧ f v ≤ b*(w v : Rat)) :
    a*(mass xs w test : Rat) ≤ ((xs.filter fun v => decide (test v)).map f).sum ∧
    ((xs.filter fun v => decide (test v)).map f).sum ≤ b*(mass xs w test : Rat) ∧
    mass xs w test ≤ (xs.map w).sum := by
  classical
  unfold mass
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have step := ih (fun v hv => per v (List.mem_cons_of_mem _ hv))
    rw [List.filter_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    by_cases hx : test x
    · have h := per x (by simp) hx
      simp only [hx,decide_true,ite_true,List.map_cons,List.sum_cons,Rat.natCast_add]
      exact ⟨by grind only,by grind only,Nat.add_le_add_left step.2.2 _⟩
    · simp only [hx,decide_false,Bool.false_eq_true,ite_false,Nat.zero_add]
      exact ⟨step.1,step.2.1,by omega⟩

variable {m : Nat} (t : Labels d m) (test : Masks.Mask m → Bool)

theorem listed {v : Point d} (mem : v ∈ (body d t test).all) : v ∈ Sequence.order d := by
  rw [Padded.listed] at mem
  exact (Sequence.order_perm d).mem_iff.mpr mem

theorem whole : ((body d t test).all.map (w d)).sum = 3*T d :=
  (account d t test).trans (LoadScale.ends (M d) (A d) (h d)).2.2

open Classical in
theorem subset (fine : Precision d p q L) (owns : Point d → Prop)
    (f : Point d → Rat)
    (matchK : ∀ v ∈ (body d t test).all, owns v → f v = κ d p q v) :
    let xs := (body d t test).all
    let sum := ((xs.filter fun v => decide (owns v)).map f).sum
    (mass xs (w d) owns : Rat)*unit d - error d L/4 ≤ sum ∧
    sum ≤ (mass xs (w d) owns : Rat)*unit d ∧ sum ≤ 3*radius 600 := by
  intro xs sum
  have wp := unit_pos d
  have per (v : Point d) (hv : v ∈ xs) (selected : owns v) :
      ((1-3*radius q)*unit d)*(w d v:Rat) ≤ f v ∧ f v ≤ unit d*(w d v:Rat) := by
    rw [matchK v hv selected]
    have low : 2 ≤ q := by have := fine.scale; omega
    have b := (pointwise d fine.two fine.fine low v (listed d t test hv)).2
    unfold wanted at b
    grind only
  obtain ⟨lo,hi,sz⟩ := filtered xs (w d) owns f _ _ per
  have total : (xs.map (w d)).sum = 3*T d := whole d t test
  rw [total] at sz
  have bound := Rat.natCast_le_natCast.mpr sz
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at bound
  have big := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt wp)
  have a : unit d*(mass xs (w d) owns:Rat) ≤ 3*radius 600 := by
    have eq := unit_T d
    grind only
  have drift := Rat.mul_le_mul_of_nonneg_left a (radius_nonneg q)
  have gap := (accumulated d fine).1
  change _ ≤ sum at lo
  change sum ≤ _ at hi
  grind

theorem first_lower (fine : Precision d p q L) :
    radius 600/2 - error d L/4 ≤ κ d p q .first := by
  have yes : Vertex.first ∈ Sequence.order d := by
    exact (Sequence.order_perm d).mem_iff.mpr List.mem_cons_self
  have low : 2 ≤ q := by have := fine.scale; omega
  have hκ := (pointwise d fine.two fine.fine low _ yes).2.1
  have ends := LoadScale.ends (M d) (A d) (h d)
  have gt : T d < 2*first d := ends.1
  have ge := Rat.natCast_le_natCast.mpr (Nat.le_of_lt gt)
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at ge
  have a := Rat.mul_le_mul_of_nonneg_left ge (Rat.le_of_lt (unit_pos d))
  rw [unit_T] at a
  have lb : radius 600/2 ≤ wanted d .first := by
    change _ ≤ (first d:Rat)*unit d
    grind
  have sm : radius q ≤ 1/4 := Rat.le_trans (radius_mono 2 q low) (by decide +kernel)
  have app := Rat.mul_le_mul_of_nonneg_left lb (show 0 ≤ 1-3*radius q by grind)
  have e := (accumulated d fine).1
  have pos := Rat.mul_pos (radius_pos q) (radius_pos 600)
  grind

end
end Bridge.Chain
