import Bridge.HullTriangles

namespace Bridge.HullTransfer
open ConvexUnfolding BinaryTarget SectionI Val RationalArea
open SectionC.DyadicBounds (power power_add power_pos power_ne_zero power_mono power_one_le)
open SectionC.CircuitBounds
open Column HullLabels HullTriangles
set_option maxRecDepth 15000
set_option maxHeartbeats 1300000

def tolerance (A k : Nat) := power A * (Con.squeezeOf k * Con.squeezeOf k)

theorem schedule (A C k : Nat) (hk : A + 14*C + 9 ≤ k) :
    tolerance A k ≤ power C ∧
    336 * tolerance A k * power C * power C < Con.squeezeOf k * (1 / power (12*C)) := by
  unfold tolerance
  have hQ := power_pos k
  have hA := power_pos A
  have hC := power_pos C
  have hD := power_pos (12*C)
  have one := power_one_le C
  have s := squeezeOf_pos k
  have iq : Con.squeezeOf k * power k = 1 := by
    unfold Con.squeezeOf
    have := power_ne_zero k
    grind
  have id : (1 / power (12*C)) * power (12*C) = 1 := by
    have := power_ne_zero (12*C)
    grind
  have bound : power (A+C+C+12*C+9) ≤ power k := power_mono _ _ (by omega)
  rw [power_add,power_add,power_add,power_add,power_9] at bound
  have small : power A ≤ power (k+k) := power_mono _ _ (by omega)
  rw [power_add] at small
  generalize Con.squeezeOf k = t at iq s ⊢
  generalize power k = q at iq hQ small bound
  generalize power A = a at hA small bound ⊢
  generalize power C = c at hC one bound ⊢
  generalize power (12*C) = d at hD id bound ⊢
  constructor
  · have le := Rat.mul_le_mul_of_nonneg_left small (Rat.le_of_lt (Rat.mul_pos s s))
    rw [show t*t*(q*q) = (t*q)*(t*q) by grind,iq] at le
    grind
  · apply rat_lt_of_mul _ _ _ (Rat.mul_pos (Rat.mul_pos hQ hQ) hD)
    have left : 336*(a*(t*t))*c*c*(q*q*d) = 336*(a*c*c*d)*((t*q)*(t*q)) := by grind
    have right : t*(1/d)*(q*q*d) = (t*q)*((1/d)*d)*q := by grind
    rw [left,right,iq,id]
    have pos := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hA hC) hC) hD
    grind

variable {C A k : Nat} {ref phys : List Q3}

def Bits (ref : List Q3) (C : Nat) := ∀ i, i < ref.length → PtBits (pointAt ref i) C

theorem gap (bits : Bits ref C) {a b c : Nat} (ha : a < ref.length)
    (hb : b < ref.length) (hc : c < ref.length) (strict : StrictTri ref a b c) :
    GapTri ref a b c (1 / power (12*C)) := by
  have positive : 0 < 1 / power (12*C) := inverse_positive _ (power_pos _)
  have sharp (x : Nat) (hx : x < ref.length) (nz : ori ref a b c x ≠ 0) :
      1 / power (12*C) ≤ ori ref a b c x ∨ ori ref a b c x ≤ -(1 / power (12*C)) :=
    orient_gap _ _ _ _ _ (bits a ha) (bits b hb) (bits c hc) (bits x hx) nz
  rcases strict with h|h
  · left
    intro x hx na nb nc
    have gt := h x hx na nb nc
    exact (sharp x hx (by grind)).resolve_right (by grind)
  · right
    intro x hx na nb nc
    have lt := h x hx na nb nc
    exact (sharp x hx (by grind)).resolve_left (by grind)

theorem box (bits : Bits ref C) (k : Nat) (v : Nat) (hv : v < ref.length) :
    VBounded (scaleZ (Con.squeezeOf k) (pointAt ref v)) (power C) := by
  obtain ⟨x,y,z⟩ := bits v hv
  have pos := squeezeOf_pos k
  have hi := squeezeOf_le_one k
  refine ⟨bounded_of_ratBits _ _ x,bounded_of_ratBits _ _ y,?_⟩
  have h := bounded_scale (Con.squeezeOf k) _ _ (by grind) (bounded_of_ratBits _ _ z)
  apply bounded_mono _ _ _ h
  have m := Rat.mul_nonneg (show 0 ≤ 1-Con.squeezeOf k by grind) (Rat.le_of_lt (power_pos C))
  grind

structure Close (ref phys : List Q3) (C A k : Nat) : Prop where
  bits : Bits ref C
  same : phys.length = ref.length
  scale : A + 14*C + 9 ≤ k
  near : ∀ v, v < ref.length →
    VBounded (sub3 (pointAt phys v) (scaleZ (Con.squeezeOf k) (pointAt ref v))) (tolerance A k)

theorem Close.supports {flags : List Bool} (p : Close ref phys C A k)
    (length : ref.length = vertices flags) (sup : Supports flags ref) :
    Supports flags phys := by
  obtain ⟨small,step⟩ := schedule A C k p.scale
  have one (t : Triangle) (bound : t.1 < vertices flags ∧ t.2.1 < vertices flags ∧
      t.2.2 < vertices flags) (h : StrictTri ref t.1 t.2.1 t.2.2) :
      StrictTri phys t.1 t.2.1 t.2.2 := by
    rw [← length] at bound
    exact strictTri_transfer ref phys p.same _ _ _ _ (squeezeOf_pos k) p.near
      (box p.bits k) small step _ _ _ bound.1 bound.2.1 bound.2.2
      (gap p.bits bound.1 bound.2.1 bound.2.2 h)
  exact ⟨fun t ht => one t ((corners flags).1 t ht) (sup.1 t ht),
    fun i hi => one _ ((corners flags).2 i hi) (sup.2 i hi)⟩

theorem Close.accepted {flags : List Bool} (p : Close ref phys C A k)
    (length : ref.length = vertices flags) (sup : Supports flags ref)
    {column : Triangle → Rat} {outside : Nat → Rat} (areas : Areas flags phys column outside) :
    ∃ M, BinaryTarget.parseMesh (HullBody.word flags phys (area flags column outside)) = some M ∧
      RegisteredPatch.Body (HullBody.data flags phys (area flags column outside)) M flags id :=
  HullTriangles.accepted flags phys column outside (p.same.trans length)
    (p.supports length sup) areas

end Bridge.HullTransfer
