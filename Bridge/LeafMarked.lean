import Bridge.LeafMarkUpper

namespace Bridge.Leaf
open SingleCut SingleCut.Marked

variable {n : Nat} (I : Instance n)

abbrev Reversals (x y : Fin n → Bool) :=
  Walk (Flip (Marked.valid I.nodes)) (price (formula I.nodes)) x y

theorem instance_budget (bound : Nat) :
    (∃ k, Flips I.problem I.initial I.final k ∧ k ≤ bound) ↔
      ∃ y k, Reversals I I.start y k ∧ y I.marked ≠ I.start I.marked ∧ 2*k + 18 ≤ bound := by
  let m := (I.marked, !(I.start I.marked))
  have gateEq : I.problem.cnf = gate (formula I.nodes) m := rfl
  have start : I.start m.1 ≠ m.2 := by simp [m]
  refine (marked_budget gateEq start bound).trans ?_
  unfold Original Reversals
  rw [models_formula]
  have eq (y : Fin n → Bool) : y m.1 = m.2 ↔ y I.marked ≠ I.start I.marked := by
    unfold m
    dsimp only
    cases y I.marked <;> cases I.start I.marked <;> decide
  simp only [eq]

variable {r : Nat} {x y : Fin n → Bool} {k : Nat}

def Uniform (r : Nat) : Prop := ∀ i, ((formula I.nodes).map (imbalance i)).sum = r

private theorem uniform_price (equal : Uniform I r) (e : Flip (Marked.valid I.nodes) x y) :
    price (formula I.nodes) x y = 6 + r := by
  obtain ⟨_,_,_,diff,same⟩ := e
  rw [price_flip diff same,charge,equal]

theorem uniform_unweight (equal : Uniform I r) (p : Reversals I x y k) :
    ∃ l, Path (Flip (Marked.valid I.nodes)) x y l ∧ k = (6+r)*l := by
  induction p with
  | refl => exact ⟨0,.refl _,by simp⟩
  | step e _ ih =>
    obtain ⟨l,q,eq⟩ := ih
    exact ⟨_,.step e q,by rw [uniform_price I equal e,eq,unitCost,Nat.mul_add,Nat.mul_one]⟩

theorem uniform_weight (equal : Uniform I r) (p : Path (Flip (Marked.valid I.nodes)) x y k) :
    Reversals I x y ((6+r)*k) := by
  induction p with
  | refl => rw [Nat.mul_zero]; exact .refl _
  | step e _ ih =>
    rw [unitCost,Nat.mul_add,Nat.mul_one]
    have q := Walk.step e ih
    rw [uniform_price I equal e] at q
    exact q

theorem uniform_budget (equal : Uniform I r) (bound : Nat) :
    (∃ k, Flips I.problem I.initial I.final k ∧ k ≤ bound) ↔
      ∃ y l, Path (Flip (Marked.valid I.nodes)) I.start y l ∧
        y I.marked ≠ I.start I.marked ∧ (12+2*r)*l + 18 ≤ bound := by
  rw [instance_budget]
  have reprice (l : Nat) : 2*((6+r)*l) = (12+2*r)*l := by
    rw [← Nat.mul_assoc, Nat.mul_add]
  constructor
  · rintro ⟨y,k,p,h,le⟩
    obtain ⟨l,q,eq⟩ := uniform_unweight I equal p
    rw [eq, reprice] at le
    exact ⟨_,_,q,h,le⟩
  · rintro ⟨y,l,p,h,le⟩
    exact ⟨_,_,uniform_weight I equal p,h,by rwa [reprice]⟩

theorem four_budget (equal : Uniform I 4) (bound : Nat) :
    (∃ k, Flips I.problem I.initial I.final k ∧ k ≤ bound) ↔
      ∃ y l, Path (Flip (Marked.valid I.nodes)) I.start y l ∧
        y I.marked ≠ I.start I.marked ∧ 20*l + 18 ≤ bound :=
  uniform_budget I equal bound

end Bridge.Leaf
