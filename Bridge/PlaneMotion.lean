import Bridge.PlaneTransfer
import Bridge.EmitDrawCases
import Bridge.ChainPlaced

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.PropW SectionI.TheoremT SectionI.Val
open SectionC.DyadicBounds SectionC.CircuitBounds RationalArea
open RationalTreeDevelopment RationalDevelopmentCertificate
open SingleCut Chain.Cuts GuardErrors Lean.Grind
noncomputable section
set_option maxHeartbeats 650000

private theorem coords {v : Point Rat} {B : Rat} (lim : n1 v ≤ B) :
    Bounded v.1 B ∧ Bounded v.2 B := by
  have a := le_abs v.1
  have b := le_abs v.2
  have c := neg_abs_le v.1
  have d := neg_abs_le v.2
  unfold n1 at lim
  unfold Bounded
  grind only

private theorem effect {t B w : Rat} {v u : Rat} (ht : 0 < t) (hi : t ≤ 1)
    (p : 0 ≤ B) (l : Bounded (v-t*u) (t*t*B)) (s : Bounded u B) (b : B ≤ 5*w) :
    Bounded v (16*w*t) := by
  have e := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt ht)
  have d := Rat.mul_le_mul_of_nonneg_right e p
  have h := bounded_scale t u B (Rat.le_of_lt ht) s
  have f := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt ht)
  have m := Rat.mul_nonneg (Rat.le_of_lt ht) p
  unfold Bounded at l h ⊢
  grind only

def topPoint (v : Point Rat) (a : Q3) : Q3 := ⟨v.1,v.2,a.z⟩

namespace Scene
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

abbrev expense (M : Mesh) (C A k : Nat) :=
  HullTransfer.tolerance (frameBits M C A+4) k

theorem motion {i : Nat} (hi : i < M.faces.length) (j : Fin 3) (a : Q3)
    (eq : corner (z.reference i) j = (a.x,a.y)) (bits : PtBits a C) :
    Move (C+2) (expense M C A k) a (topPoint (corner (z.actual i) j) a) := by
  have r := coords (z.bound.near i hi j)
  rw [eq] at r
  have v := coords (z.bound.speed i hi j)
  have h := effect z.bound.pos z.small z.bound.rad
    (v:=(corner (z.actual i) j).1-a.x) (u:=(z.speed i j).1) r.1 v.1 z.size
  have l := effect z.bound.pos z.small z.bound.rad
    (v:=(corner (z.actual i) j).2-a.y) (u:=(z.speed i j).2) r.2 v.2 z.size
  have e : expense M C A k = 16*power (frameBits M C A)*t k := by
    rw [expense,HullTransfer.tolerance,power_add,show power 4 = 16 by decide +kernel,
      t]
    grind only
  have ⟨bx,by',bz⟩ := bits
  rw [e]
  refine ⟨⟨by omega,by omega,by omega⟩,h,l,?_⟩
  have low := bounded_nonnegative _ _ h
  change Bounded (a.z-a.z) _
  unfold Bounded
  grind only

theorem safe (budget : frameBits M C A+4+14*(C+2)+9 ≤ k) :
    Safe (C+2) (expense M C A k) := Safe.schedule budget
end Scene

set_option maxRecDepth 16000 in
private theorem numerical {F C A n f k : Nat}
    (root : Enough F C A k (digits n (fractionBits n f+150)))
    (big : 2*(901+n)+8*C+GuardBudget.bits (GuardErrors.precision F C A)+16 ≤ f) :
    GuardBudget.bits (GuardErrors.precision F C A)+4+14*(C+2)+9 ≤ k := by
  unfold GuardErrors.Enough digits fractionBits at root
  unfold GuardBudget.bits GuardErrors.precision at root big ⊢
  omega

theorem solid_budget (s : Emit.Fixed.Tuning) (I : Emit.Fixed.Input) {M : Mesh}
    (reg : s.Registered I M) :
    frameBits M (s.C I) (s.A I)+4+14*(s.C I+2)+9 ≤ s.k I := by
  have root := (s.bounds I).root
  have f := s.windows I
  rw [frameBits,Concrete.face_count I.2 reg]
  exact numerical root f
end
end Bridge.Forward
