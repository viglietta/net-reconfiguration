import Bridge.Padded

namespace Bridge.SizeGraph
open SingleCut SingleCut.Digits SingleCut.Marked Padded
noncomputable section
variable {ι : Type}

private theorem digit_bound (xs : List Nat) (a : Nat) (small : ∀ v ∈ xs, v < 16) :
    number xs a < (a+1)*16^xs.length := by
  induction xs with
  | nil => simp [number]
  | cons v xs ih =>
    have hv := small v (by simp)
    specialize ih (fun z h => small z (by simp [h]))
    rw [number,List.length_cons,Nat.pow_succ,← Nat.mul_assoc]
    omega

private theorem digits_map {α : Type} (xs : List α) (f : α → Nat)
    (a : Nat) (small : ∀ v ∈ xs, f v < 16) :
    number (xs.map f) a < (a+1)*16^xs.length := by
  have h := digit_bound (xs.map f) a (by
    intro v hv
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp hv
    exact small u m)
  rwa [List.length_map] at h

private theorem join (xs ys : List Nat) (a : Nat) :
    number xs (number ys a) = number (xs ++ ys) a := by
  induction xs with
  | nil => rfl
  | cons v xs ih => simp [number,ih]

variable (d : Problem ι)
def radius := 16 ^ (d.cnf.length + d.variables.length)

private theorem target_bound : d.target < (d.variables.length + 1)*radius d := by
  unfold Problem.target Digits.target clauseTarget variableTarget
  rw [join]
  have h := digit_bound ((d.cnf.map List.length) ++ d.variables.map (fun _ => 1))
    d.variables.length (by
      intro v hv
      rcases List.mem_append.mp hv with h|h
      · obtain ⟨C,c,rfl⟩ := List.mem_map.mp h
        have := d.width C c
        omega
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        decide)
  simpa only [List.length_append,List.length_map,radius] using h

private theorem total_weight : d.W ≤ d.labels.length * (2 * radius d) := by
  classical
  have bound (l : Lit ι) : d.weight l ≤ 2 * radius d := by
    let rs := d.cnf ++ d.variables.map labels
    have small (C : Clause ι) (m : C ∈ rs) : count (fun k => k = l) C < 16 := by
      have := count_le (fun k => k = l) C
      rcases List.mem_append.mp m with h|h
      · have := d.width C h
        omega
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        exact Nat.lt_of_le_of_lt (count_le _ _) (by simp [labels])
    have h := digits_map rs _ 1 small
    simp only [rs,List.length_append,List.length_map] at h
    exact Nat.le_of_lt h
  unfold Problem.W
  induction d.labels with
  | nil => simp
  | cons l ls ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := bound l
    omega

private theorem slack : d.Y < radius d := by
  unfold Problem.Y
  rw [Slots.total]
  have h := digits_map d.cnf (fun C => C.length - 1) 0
    (fun C c => by have := d.width C c; omega)
  simp only [Nat.one_mul,Nat.zero_add] at h
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

theorem labels_length : d.labels.length = 2 * d.variables.length := by
  unfold Problem.labels
  induction d.variables with
  | nil => rfl
  | cons i xs ih => simp [Digits.labels,ih,Nat.mul_add,Nat.add_comm]; omega

theorem bits : d.B.log2 ≤ 5*d.variables.length + 4*d.cnf.length + 8 := by
  have w := total_weight d
  rw [labels_length,Nat.mul_assoc,Nat.mul_left_comm d.variables.length 2] at w
  have h : d.B < (512*2^d.variables.length)*radius d := by
    have hv := Nat.lt_two_pow_self (n := d.variables.length)
    have cmp := Nat.mul_le_mul_right (radius d) (show d.variables.length+1 ≤ 2^d.variables.length from hv)
    have t := target_bound d
    have y := slack d
    rw [Nat.add_mul,Nat.one_mul] at cmp t
    rw [Nat.mul_assoc]
    unfold Problem.B
    omega
  have power : (512*2^d.variables.length)*radius d =
      2^(5*d.variables.length + 4*d.cnf.length + 8 + 1) := by
    rw [show 5*d.variables.length + 4*d.cnf.length + 8 + 1 =
        9+d.variables.length+4*(d.cnf.length + d.variables.length) by omega,
      Nat.pow_add,Nat.pow_add, Nat.pow_mul]
    rfl
  rw [power] at h
  exact Nat.le_of_lt_succ ((Nat.log2_lt (show d.B ≠ 0 by unfold Problem.B; omega)).mpr h)

end
end Bridge.SizeGraph
