import Bridge.EmitRootFlux
import Bridge.EmitCrossCosts

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.Hol SectionI.H1Cert
open SingleCut Chain Chain.Cuts ColumnFaces
open Chain.Patch (dart)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 550000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q L H C A k f : Nat} {mask : List Bool}
    (s : Scene I reg p q H C A k f mask)
open SectionI.Ext SectionC.DyadicBounds SectionC.CircuitBounds
open SectionJ.TheoremT.SourcePhase
variable (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf))

abbrev charged (c p q : Nat) :=
  lsum (component reg a j c) (charge I.problem p q)

def firstMoment (c p q : Nat) : Q2 :=
  let S := component reg a j c
  let w := charge I.problem p q
  let P := position I.problem p q
  (lsum S fun i => w i * (P i).1, lsum S fun i => w i * (P i).2)

def weight (c : Nat) :=
  mass (Padded.body I.problem (rows reg) (fun _ => false)).all (Padded.w I.problem)
    (load reg (hinges I reg a j) c)

theorem weight_left : weight reg a j 0 = RowOwnership.physicalWeight (frameOf reg)
    (ExteriorRoute.outside reg.join) I rfl a j := by
  unfold weight
  rw [Padded.listed]
  rfl

theorem weight_total : weight reg a j 0 + weight reg a j 1 = 3*Padded.T I.problem := by
  classical
  have complement (v : Padded.Point I.problem) :
      load reg (hinges I reg a j) 1 v ↔ ¬ load reg (hinges I reg a j) 0 v := by
    have one := RowOwnership.physical (frameOf reg) (ExteriorRoute.outside reg.join)
      I rfl a j v .right
    have zero := RowOwnership.physical (frameOf reg) (ExteriorRoute.outside reg.join)
      I rfl a j v .left
    rw [Sequence.right] at one
    rw [Sequence.left] at zero
    change Reach (forest reg _) (Sequence.num I.problem v) 1 ↔
      ¬ Reach (forest reg _) (Sequence.num I.problem v) 0
    exact one.trans (show Plan.owner a j v = false ↔ ¬ _ from by
      rw [zero]
      change Plan.owner a j v = false ↔ ¬ Plan.owner a j v = true
      cases Plan.owner a j v <;> decide)
  rw [← Chain.whole I.problem (rows reg) (fun _ => false)]
  unfold weight mass
  generalize (Padded.body I.problem (rows reg) (fun _ => false)).all = xs
  induction xs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons]
    by_cases h : load reg (hinges I reg a j) 0 v
    · rw [ite_eq_left h,ite_eq_right (fun k => (complement v).mp k h)]
      omega
    · rw [ite_eq_right h,ite_eq_left ((complement v).mpr h)]
      omega

private theorem mapped (xs : List Nat) (b : Nat → Rat) : lsum xs b = (xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [lsum_cons,List.map_cons,List.sum_cons,ih]

theorem limits (fine : Precision I.problem p q L) (c : Nat) :
    (weight reg a j c:Rat)*unit I.problem - error I.problem L/4 ≤ charged reg a j c p q ∧
    charged reg a j c p q ≤ (weight reg a j c:Rat)*unit I.problem ∧
    charged reg a j c p q ≤ 3 * radius 600 := by
  classical
  have h := Chain.subset I.problem (rows reg) (fun _ => false) fine
    (load reg (hinges I reg a j) c)
    (fun v => charge I.problem p q (Sequence.num I.problem v))
    (fun _ hv _ => charge_at (Chain.listed _ _ _ hv) rfl _ _)
  unfold charged component branch
  rw [mapped,List.map_map]
  exact h

theorem charges (fine : Precision I.problem p q L) :
    let t := charged reg a j 0 p q
    let u := charged reg a j 1 p q
    let err := error I.problem L
    Bounded (t - offset I reg a j * unit I.problem - radius 600) err ∧
      Bounded (t + u - 3*radius 600) err := by
  have left := limits reg a j fine 0
  have right := limits reg a j fine 1
  have tot : (weight reg a j 0:Rat) + weight reg a j 1 = 3*(Padded.T I.problem:Rat) := by
    exact_mod_cast weight_total reg a j
  have step := congrArg (fun x : Rat => x * unit I.problem) tot
  have eq := unit_T I.problem
  have e := (accumulated I.problem fine).1
  have nn := Rat.mul_nonneg (radius_nonneg q) (radius_nonneg 600)
  have off : offset I reg a j = (weight reg a j 0:Rat) - Padded.T I.problem := by
    rw [weight_left]
    rfl
  rw [off]
  unfold Bounded
  grind only

end
end Bridge.Forward.Fan
