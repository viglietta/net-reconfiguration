import Bridge.Plan
import Bridge.LeafCost

namespace Bridge.Leaf
open SingleCut SingleCut.Spokes Plan
variable {ι J : Type} {s m : Nat}

def point : Site ι J → Vertex ι J s
  | .pair l .P => .P l
  | .pair l .Q => .Q l
  | .pair l .Y => .Y l
  | .ordinary i => .ordinary i

def Numbered (t : Table ι J s m) (num : Vertex ι J s → Nat)
    (inc : Nat → Fin m → Prop) : Prop :=
  ∀ z e, inc (num (point z)) e ↔
    ((t.row e).ends.1 = point z ∨ (t.row e).ends.2 = point z)

def Sole (inc : Nat → Fin m → Prop) (v : Nat) (a : Masks.Mask m) (i : Fin m) : Prop :=
  ∀ e, inc v e ∧ a e = true ↔ e = i

def Step (valid : Masks.Mask m → Bool) (inc : Nat → Fin m → Prop)
    (a b : Masks.Mask m) : Prop :=
  Masks.Step valid a b ∧ ∃ v i j, i ≠ j ∧ Sole inc v a i ∧ Sole inc v b j

theorem Step.symmetric {valid : Masks.Mask m → Bool} {inc : Nat → Fin m → Prop}
    {a b : Masks.Mask m} (h : Step valid inc a b) : Step valid inc b a := by
  obtain ⟨e,v,i,j,neq,ha,hb⟩ := h
  exact ⟨e.symmetric,v,j,i,neq.symm,hb,ha⟩

end Bridge.Leaf
