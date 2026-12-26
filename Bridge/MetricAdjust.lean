import Bridge.MetricAdjustDown
import Bridge.LeafMarked

namespace Bridge.Metric.Adjust
open SingleCut SingleCut.Marked Leaf
variable {n : Nat} (I : Instance n)

def Budget (b : Nat) := ∃ k, Flips I.problem I.initial I.final k ∧ k + 10 ≤ b

def MarkedBudget (b : Nat) :=
  ∃ y k, Reversals I I.start y k ∧ y I.marked ≠ I.start I.marked ∧ 2*k + 28 ≤ b

theorem budget (b : Nat) : Budget I b ↔ MarkedBudget I b := by
  constructor
  · rintro ⟨k,p,lim⟩
    obtain ⟨y,j,q,h,le⟩ := (instance_budget I k).mp ⟨k,p,Nat.le_refl _⟩
    exact ⟨y,j,q,h,by omega⟩
  · rintro ⟨y,j,q,h,le⟩
    obtain ⟨k,p,lim⟩ := (instance_budget I (2*j+18)).mpr ⟨y,j,q,h,Nat.le_refl _⟩
    exact ⟨k,p,by omega⟩

theorem uniform_budget {r : Nat} (equal : Uniform I r) (b : Nat) :
    MarkedBudget I b ↔ ∃ y k, Path (Flip (Marked.valid I.nodes)) I.start y k ∧
      y I.marked ≠ I.start I.marked ∧ (12+2*r)*k + 28 ≤ b := by
  rw [← budget]
  constructor
  · rintro ⟨k,p,lim⟩
    obtain ⟨y,j,q,h,le⟩ := (Leaf.uniform_budget I equal k).mp ⟨k,p,Nat.le_refl _⟩
    exact ⟨y,j,q,h,by omega⟩
  · rintro ⟨y,j,q,h,le⟩
    obtain ⟨k,p,lim⟩ := (Leaf.uniform_budget I equal ((12+2*r)*j+18)).mpr
      ⟨y,j,q,h,Nat.le_refl _⟩
    exact ⟨k,p,by omega⟩

theorem four_budget (equal : Uniform I 4) (b : Nat) :
    MarkedBudget I b ↔ ∃ y k, Path (Flip (Marked.valid I.nodes)) I.start y k ∧
      y I.marked ≠ I.start I.marked ∧ 20*k + 28 ≤ b :=
  uniform_budget I equal b

end Bridge.Metric.Adjust
