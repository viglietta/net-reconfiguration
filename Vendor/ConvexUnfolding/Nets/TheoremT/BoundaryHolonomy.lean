module

public import ConvexUnfolding.Nets.Fibers.CutHolonomy

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Boundary cancellation with balanced stars

The cyclic-star proof uses only equality of the incoming and outgoing face
multisums. This weaker interface permits root stars in an unordered capped
source disk. Internal edges cancel and the boundary may have two exceptional
edges issuing from one root.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.Fib.Hol

attribute [local simp] Rat.add_zero Rat.zero_add

def FaceBalance (lf : Nat → Nat → Nat) (z : Nat) (l : List Nat) : Prop :=
  ∀ b : Nat → Rat, lsum l (fun w => b (lf w z))=lsum l (fun w => b (lf z w))

theorem faceBalance_of_cyclic (lf : Nat → Nat → Nat) (z : Nat) (l : List Nat)
    (h : Cyclic lf z l) : FaceBalance lf z l := fun b => cyc_sum lf z l h b

variable (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)

theorem star_sum_balance (e p : Point Rat) (z : Nat) (l : List Nat)
    (h : FaceBalance lf z l) :
    lsum l (Phi pos u lf e p z) = -(kap pos u lf z l)*dot e (sub p (pos z)) := by
  have hp : ∀ w ∈ l, Phi pos u lf e p z w =
      (det e (u (lf w z) z)-det e (u (lf z w) z))-
        (rotOf pos u (lf z w) z w-rotOf pos u (lf w z) z w)*dot e (sub p (pos z)) := by
    intro w _; unfold Phi sigS; grind
  rw [lsum_congr l _ _ hp,lsum_sub,lsum_sub,h (fun F => det e (u F z)),lsum_mul]
  unfold kap; grind

/-- Every internal edge cancels. No assumption is made about boundary edges. -/
theorem boundary_sum (S : List Nat) (hS : S.Nodup) (nb : Nat → List Nat)
    (hnb : ∀ z ∈ S, (nb z).Nodup)
    (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w) (e p : Point Rat) :
    lsum S (fun z => lsum (nb z) (Phi pos u lf e p z)) =
      lsum S (fun z => lsum (nb z) (fun w => if w ∈ S then 0 else Phi pos u lf e p z w)) := by
  have hsplit : ∀ z ∈ S, lsum (nb z) (Phi pos u lf e p z) =
      lsum S (fun w => if w ∈ nb z then Phi pos u lf e p z w else 0)+
        lsum (nb z) (fun w => if w ∈ S then 0 else Phi pos u lf e p z w) := by
    intro z hz
    have hw : ∀ w ∈ nb z, Phi pos u lf e p z w =
        (if w ∈ S then Phi pos u lf e p z w else 0)+
          (if w ∈ S then 0 else Phi pos u lf e p z w) := by
      intro w _; by_cases h : w ∈ S <;> simp [h]
    rw [lsum_congr _ _ _ hw,lsum_add,lsum_filter_swap (nb z) S (hnb z hz) hS]
  rw [lsum_congr _ _ _ hsplit,lsum_add]
  have ha : lsum S (fun z => lsum S (fun w => if w ∈ nb z then Phi pos u lf e p z w else 0))=0 := by
    apply lsum_antisymm; intro z hz w hw
    by_cases hwz : w ∈ nb z
    · have hzw := hsym z hz w hw hwz
      have hh := pair_antisymm pos u lf e p z w (hint z hz w hwz hw)
      simp only [hwz,hzw,ite_true]; grind
    · have hzw : z ∉ nb w := fun h => hwz (hsym w hw z hz h)
      simp [hwz,hzw]
  rw [ha,Rat.zero_add]

theorem boundary_holonomy (S : List Nat) (hS : S.Nodup) (nb : Nat → List Nat)
    (hnb : ∀ z ∈ S, (nb z).Nodup) (hbal : ∀ z ∈ S, FaceBalance lf z (nb z))
    (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w) (e p : Point Rat) :
    lsum S (fun z => lsum (nb z) (fun w => if w ∈ S then 0 else Phi pos u lf e p z w))=
      -qS pos u lf nb S e p := by
  rw [← boundary_sum pos u lf S hS nb hnb hsym hint e p]
  unfold qS
  rw [← lsum_neg]
  apply lsum_congr; intro z hz
  rw [star_sum_balance pos u lf e p z (nb z) (hbal z hz)]; grind

theorem closed_holonomy (S : List Nat) (hS : S.Nodup) (nb : Nat → List Nat)
    (hnb : ∀ z ∈ S, (nb z).Nodup) (hbal : ∀ z ∈ S, FaceBalance lf z (nb z))
    (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (hclosed : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w) (e p : Point Rat) :
    qS pos u lf nb S e p=0 := by
  have h := boundary_holonomy pos u lf S hS nb hnb hbal hsym hint e p
  have hz : lsum S (fun z => lsum (nb z) (fun w => if w ∈ S then 0 else Phi pos u lf e p z w))=0 := by
    rw [lsum_congr S _ (fun _ => 0) (by
      intro z hz
      rw [lsum_congr (nb z) _ (fun _ => 0) (by intro w hw; simp [hclosed z hz w hw]),lsum_zero])]
    exact lsum_zero S
  rw [hz] at h
  grind

/-- Two surviving boundary edges at one vertex. All other boundary edges are
retained hinges; internal cut edges need only the common strain condition. -/
theorem two_boundary_holonomy (S : List Nat) (hS : S.Nodup) (nb : Nat → List Nat)
    (hnb : ∀ z ∈ S, (nb z).Nodup) (hbal : ∀ z ∈ S, FaceBalance lf z (nb z))
    (hsym : ∀ z ∈ S, ∀ w ∈ S, w ∈ nb z → z ∈ nb w)
    (x y v : Nat) (hx : x ∈ S) (hy : y ∉ S) (hv : v ∉ S) (hyv : y≠v)
    (hxy : y ∈ nb x) (hxv : v ∈ nb x)
    (hhinge : ∀ z ∈ S, ∀ w ∈ nb z, w ∉ S → ¬(z=x ∧ (w=y ∨ w=v)) →
      u (lf z w) z=u (lf w z) z ∧ u (lf z w) w=u (lf w z) w)
    (hint : ∀ z ∈ S, ∀ w ∈ nb z, w ∈ S → EdgeCompat pos u lf z w) (e p : Point Rat) :
    Phi pos u lf e p x y+Phi pos u lf e p x v = -qS pos u lf nb S e p := by
  have hsplit : ∀ z ∈ S,
      lsum (nb z) (fun w => if w ∈ S then 0 else Phi pos u lf e p z w)=
        if z=x then Phi pos u lf e p x y+Phi pos u lf e p x v else 0 := by
    intro z hz
    have hw : ∀ w ∈ nb z, (if w ∈ S then 0 else Phi pos u lf e p z w)=
        (if w=y then (if z=x then Phi pos u lf e p x y else 0) else 0)+
        (if w=v then (if z=x then Phi pos u lf e p x v else 0) else 0) := by
      intro w hw
      by_cases hwS : w ∈ S
      · have hwy : w≠y := fun h => hy (h ▸ hwS)
        have hwv : w≠v := fun h => hv (h ▸ hwS)
        simp [hwS,hwy,hwv]
      · by_cases hzx : z=x
        · subst z
          by_cases hwy : w=y
          · subst w; simp [hy,hyv]
          · by_cases hwv : w=v
            · subst w; simp [hv,Ne.symm hyv]
            · obtain ⟨h1,h2⟩ := hhinge x hz w hw hwS (by simp [hwy,hwv])
              rw [hinge_zero pos u lf e p x w h1 h2]
              simp [hwS,hwy,hwv]
        · obtain ⟨h1,h2⟩ := hhinge z hz w hw hwS (by simp [hzx])
          rw [hinge_zero pos u lf e p z w h1 h2]
          simp [hwS,hzx]
    rw [lsum_congr _ _ _ hw,lsum_add,lsum_ite_eq (nb z) (hnb z hz) y,
      lsum_ite_eq (nb z) (hnb z hz) v]
    by_cases hzx : z=x
    · subst z; simp [hxy,hxv]
    · simp [hzx]
  have h := boundary_holonomy pos u lf S hS nb hnb hbal hsym hint e p
  rw [lsum_congr _ _ _ hsplit,lsum_ite_eq S hS x] at h
  simpa only [hx,ite_true] using h

#print axioms boundary_holonomy
#print axioms closed_holonomy
#print axioms two_boundary_holonomy
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
