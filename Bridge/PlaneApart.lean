import Bridge.Drawing
import Bridge.GuardErrors

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.PropW SectionI.TheoremT SectionI.Val
open SectionC.DyadicBounds SectionC.CircuitBounds RationalArea
open RationalTreeDevelopment RationalDevelopmentCertificate
open SingleCut Chain.Cuts GuardErrors Lean.Grind
noncomputable section
set_option maxHeartbeats 650000
variable {s t : Triangle Rat}

theorem linear_apart (A B C : Rat)
    (neg : ∀ k, A*(corner s k).1 + B*(corner s k).2 + C < 0)
    (pos : ∀ k, 0 < A*(corner t k).1 + B*(corner t k).2 + C) :
    Drawing.Apart s t := by
  have place : ∃ o : Point Rat, A*o.1 + B*o.2 + C = 0 := by
    by_cases h : A = 0
    · have n : B ≠ 0 := by
        intro q
        have l := neg 0
        have m := pos 0
        rw [h,q] at l m
        grind only
      refine ⟨(0,-C/B),?_⟩
      have := Rat.div_mul_cancel (a := -C) n
      simp only
      grind only
    · refine ⟨(-C/A,0),?_⟩
      have := Rat.div_mul_cancel (a := -C) h
      simp only
      grind only
  obtain ⟨o,e⟩ := place
  have eq (x : Point Rat) : side (B,-A) o x = A*x.1 + B*x.2 + C := by
    change B*(x.2-o.2) - (-A)*(x.1-o.1) = _
    grind only
  exact ⟨(B,-A),o,fun k => by rw [eq]; exact neg k,fun k => by rw [eq]; exact pos k⟩

abbrev Lift := Fin 3 → Q3
def projected (s : Triangle Rat) (a : Lift) : Prop :=
  ∀ k, (corner s k).1 = (a k).x ∧ (corner s k).2 = (a k).y

def axis (a : Lift) := cross3 (sub3 (a 1) (a 0)) (sub3 (a 2) (a 0))

def level (a : Lift) (p : Q3) := Val.orient (a 0) (a 1) (a 2) p

theorem own_zero (a : Lift) (k : Fin 3) : level a (a k) = 0 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl <;> simp only [level,Val.orient,det3,dot3,cross3,sub3] <;> grind only

theorem plane_apart {a b : Lift} (p : projected s a) (q : projected t b)
    (aa : 0 < (axis a).z) (bb : 0 < (axis b).z)
    (l : ∀ k, level b (a k) < 0) (r : ∀ k, level a (b k) < 0) :
    Drawing.Apart s t := by
  let A := (axis a).z*(axis b).x - (axis b).z*(axis a).x
  let B := (axis a).z*(axis b).y - (axis b).z*(axis a).y
  let C := (axis b).z*dot3 (axis a) (a 0) - (axis a).z*dot3 (axis b) (b 0)
  have eq (v : Q3) : A*v.x+B*v.y+C = (axis a).z*level b v - (axis b).z*level a v := by
    have form (d : Lift) : level d v = dot3 (axis d) (sub3 v (d 0)) := rfl
    simp only [A,B,C,form,dot3,sub3]
    grind only
  apply linear_apart A B C
  · intro k
    rw [(p k).1,(p k).2,eq,own_zero]
    have v := Rat.mul_pos aa (show 0 < -level b (a k) by have := l k; grind only)
    grind only
  · intro k
    rw [(q k).1,(q k).2,eq,own_zero]
    have v := Rat.mul_pos bb (show 0 < -level a (b k) by have := r k; grind only)
    grind only
end
end Bridge.Forward
