import Bridge.EmitBudget

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding GuardErrors SectionC.DyadicBounds
noncomputable section

structure Tuning where
  Lw : Word → Word
  Hw : Word → Word
  extraA : Word → Word
  extraF : Word → Word
  extraK : Word → Word
  lp : PolyTime Lw
  hp : PolyTime Hw
  ap : PolyTime extraA
  fp : PolyTime extraF
  kp : PolyTime extraK

def tuning {l h : Word → Word} (hl : PolyTime l) (hh : PolyTime h) : Tuning where
  Lw := l
  Hw := h
  extraA _ := []
  extraF _ := []
  extraK _ := []
  lp := hl
  hp := hh
  ap := GateInit.const_poly []
  fp := GateInit.const_poly []
  kp := GateInit.const_poly []

namespace Tuning
variable (s : Tuning) (I : Input)

def L := lengthOf s.Lw I
def H := lengthOf s.Hw I
def q := s.L I + 26 + 2*N I
def p := s.q I + 1000 + 2*N I
def C := Concrete.bits I.2 (s.p I) (s.q I) (s.H I)
def needA := 8*s.p I + 80 + lengthOf s.extraA I
def A := budgetA I (s.H I) (s.needA I)
def width := GuardBudget.bits (GuardErrors.precision (Concrete.faces I.2) (s.C I) (s.A I))
def f := 2*(901+N I) + 8*s.C I + s.width I + 16 + lengthOf s.extraF I
def needK := max (2*s.p I+16) (s.A I+s.p I+4) + lengthOf s.extraK I
def k := budgetK I (s.p I) (s.q I) (s.H I) (s.A I) (s.f I) (s.needK I)

theorem fine : Chain.Precision I.2.problem (s.p I) (s.q I) (s.L I) :=
  ⟨Installed.two _,Nat.le_refl _,Nat.le_refl _⟩

theorem bounds : Bounds I (s.p I) (s.q I) (s.H I) (s.A I) (s.f I) (s.k I) :=
  (chosen I (s.p I) (s.q I) (s.H I) (s.f I) (s.needA I) (s.needK I)).2.2

theorem apexA : 8*s.p I+80 ≤ s.A I :=
  Nat.le_trans (Nat.le_add_right _ _) (chosen I (s.p I) (s.q I) (s.H I) (s.f I) (s.needA I) (s.needK I)).1

theorem minimum : s.needK I ≤ s.k I :=
  (chosen I (s.p I) (s.q I) (s.H I) (s.f I) (s.needA I) (s.needK I)).2.1

theorem apexK : 2*s.p I+16 ≤ s.k I :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (s.minimum I))

theorem slack : s.A I+s.p I+4 ≤ s.k I :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (s.minimum I))

theorem exactness : deviation (s.A I) (s.k I) ≤ radius (s.p I+4) := by
  have h := s.slack I
  have le := radius_mono (s.A I + (s.p I+4)) (2*s.k I+2*s.k I) (by omega)
  rw [deviation,t_eq,←Chain.radius_plus]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left le (power_nonneg _))
  rw [Chain.radius_plus,← Rat.mul_assoc,power_radius,Rat.one_mul]
  exact Rat.le_refl

theorem windows : 2*(901+N I)+8*s.C I+s.width I+16 ≤ s.f I := Nat.le_add_right _ _

end Tuning
end
end Bridge.Emit.Fixed
