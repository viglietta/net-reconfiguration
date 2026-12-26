import Bridge.EmitStrain
import ConvexUnfolding.Nets.Canonical.Separation
import ConvexUnfolding.Nets.Canonical.TriangleBinding

namespace Bridge.Forward
open ConvexUnfolding SectionI SectionI.Ext SectionI.Fib.FwdK SectionI.PropW
open SectionJ.Canonical SectionJ.Registered
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 18000

abbrev slot (k : Nat) : Fin 3 := ⟨k%3,Nat.mod_lt _ (by decide)⟩

def value (U : Nat → Fin 3 → Q2) (i j : Nat) (r : Row) :=
  det2 r.2.2 (sub2 (U j (slot r.2.1)) (U i (slot r.1)))

def Margins (U : Nat → Fin 3 → Q2) (d : Rat) : Prop :=
  ∀ c ∈ CanB.candFlat, c.2.2.1 ≠ 0 → ∀ a ∈ c.2.2.2, ∀ s,
    checkedSign (contactCoefficients nominalSlots c a) = some s →
      d ≤ rowSign s * value U c.2.1 c.1 (contactRow c a)

def Accepted (d : Rat) (numeral : Row → Rat) : Contact → Prop
  | .disjoint => True
  | .point R => (∀ r ∈ R, 0 < numeral r → d ≤ numeral r) ∧ ∃ r ∈ R, d ≤ numeral r
  | .edge R => ∀ r ∈ R, d ≤ numeral r
  | _ => False

variable {U : Nat → Fin 3 → Q2} {d : Rat}

theorem Margins.listed (h : Margins U d) (pos : 0 < d) (c : ContactCode)
    (hc : c ∈ CanB.candFlat) :
    Accepted d (value U c.2.1 c.1)
      (CanB.expectC (CanB.triL c.2.1) (CanB.triL c.1) c.2.2.1 c.2.2.2) := by
  have check := (Shift.all_contacts c hc).1
  unfold nominalContactCheck contactMarginCheck at check
  unfold CanB.expectC
  split
  · trivial
  · rename_i nz
    rw [ite_eq_right nz,Bool.and_eq_true] at check
    have paid (a : RowCode) (ha : a ∈ c.2.2.2)
        (sign : checkedSign (contactCoefficients nominalSlots c a) = some true) :
        d ≤ value U c.2.1 c.1 (contactRow c a) := by
      have eq : rowSign true = 1 := rfl
      simpa only [eq,Rat.one_mul] using h c hc nz a ha true sign
    split
    · rename_i pt
      rw [ite_eq_left pt] at check
      constructor
      · intro r hr v
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
        have hs := List.all_eq_true.mp check.1 a ha
        obtain ⟨s,sign⟩ := Option.isSome_iff_exists.mp hs
        cases s with
        | true => exact paid a ha sign
        | false =>
          have bad := h c hc nz a ha false sign
          change 0 < value U c.2.1 c.1 (contactRow c a) at v
          change d ≤ -1 * value U c.2.1 c.1 (contactRow c a) at bad
          grind only
      · obtain ⟨a,ha,yes⟩ := List.any_eq_true.mp check.2
        exact ⟨contactRow c a,List.mem_map.mpr ⟨a,ha,rfl⟩,paid a ha (beq_iff_eq.mp yes)⟩
    · rename_i edge
      rw [ite_eq_right edge] at check
      intro r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
      exact paid a ha (beq_iff_eq.mp (List.all_eq_true.mp check.2 a ha))

theorem nominal_corners (P : Nat → Q2) (N : Nat) (e : List Bool) (i : Nat) :
    corners3 (nominalLayout P N e i) = CanB.triOf P N e i := by
  unfold CanB.triOf nominalLayout
  dsimp only
  generalize lface (layoutOf P N e) i = f
  rfl

theorem ideal_corners (i : Nat) : corners3 (ideal i) = CanB.triL i := by
  rw [ideal,nominal_corners,actual_triangles]

theorem Margins.cross (h : Margins U d) (pos : 0 < d)
    (i j : Nat) (hi : i < 1797)
    (a : CanB.bList.contains i = false) (b : CanB.bList.contains j = true) :
    Accepted d (value U i j) (classifyPair (corners3 (ideal i)) (corners3 (ideal j))) := by
  rw [ideal_corners,ideal_corners,CanB.flat_classify separation_core j b i hi a]
  unfold CanB.expectFG
  cases e : CanB.candFlat.find? (fun c => c.1==j && c.2.1==i) with
  | none => trivial
  | some c =>
    obtain ⟨mem,rfl,rfl⟩ := CanB.find_spec i j c e
    exact h.listed pos c mem

end
end Bridge.Forward
