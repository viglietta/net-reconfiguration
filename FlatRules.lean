import FlatReach
import HardGeometry

namespace NetSpace
open SingleCut Bridge Complexity
set_option maxHeartbeats 480000
noncomputable section

def mode : Rule → Bloom.Search.Mode
  | .weak => .weak
  | .strict => .strict

inductive Moves where
  | exchange
  | leafPivot
  | leafPivotAtDegreeAtMostFive

def Moves.cap : Moves → Option Bool
  | .exchange => none
  | .leafPivot => some false
  | .leafPivotAtDegreeAtMostFive => some true

structure System where
  edges : Nat
  atVertex : Nat → Fin edges → Prop
  isNet : Rule → Masks.Mask edges → Prop
  start : Masks.Mask edges
  goal : Masks.Mask edges

namespace System
variable (s : System)

abbrev Cuts := Masks.Mask s.edges

def atMostFive (v : Nat) :=
  ∀ es : List (Fin s.edges), es.Nodup → (∀ i ∈ es, s.atVertex v i) → es.length ≤ 5

def leaf (cap : Bool) (a b : s.Cuts) : Prop :=
  ∃ v, (cap = true → s.atMostFive v) ∧
    ∃ i j, i ≠ j ∧ Leaf.Sole s.atVertex v a i ∧ Leaf.Sole s.atVertex v b j

def step (r : Rule) (k : Moves) (a b : s.Cuts) :=
  s.isNet r a ∧ s.isNet r b ∧ exchange a b ∧
    match k with
    | .exchange => True
    | .leafPivot => s.leaf false a b
    | .leafPivotAtDegreeAtMostFive => s.leaf true a b

def connects (r : Rule) (k : Moves) :=
  s.isNet r s.start ∧ s.isNet r s.goal ∧ Reach (s.step r k) s.start s.goal

def twoDifferences :=
  Metric.Adjust.Two s.start s.goal ∧ Metric.Adjust.Two s.goal s.start

def strictEndpoints :=
  s.isNet .strict s.start ∧ s.isNet .strict s.goal

end System

def Instance.system (x : Instance) : System where
  edges := x.e
  atVertex v i := incident x.mesh v i = true
  isNet r := Net x.mesh (mode r)
  start := x.start
  goal := x.goal

def Triangle.Input.system (x : Triangle.Input) : System where
  edges := x.mesh.edges.length
  atVertex := Pivot.actual x.data
  isNet := x.net
  start := x.a
  goal := x.b

theorem Instance.degree (x : Instance) (v : Nat) :
    x.system.atMostFive v ↔ picks (incident x.mesh v) ≤ 5 := by
  let es := (List.finRange x.e).filter (incident x.mesh v)
  have mem (i : Fin x.e) : i ∈ es ↔ incident x.mesh v i = true := by simp [es]
  constructor
  · intro h
    exact h es ((List.nodup_finRange _).filter _) (fun i k => (mem i).mp k)
  · intro h l nd all
    exact Nat.le_trans (List.Nodup.length_le_of_subset nd (l₂:=es)
      (fun i k => (mem i).mpr (all i k))) h

theorem Instance.leaf (x : Instance) (cap : Bool) (a b : Masks.Mask x.e) :
    x.system.leaf cap a b ↔ pivot cap x.mesh a b := by
  unfold System.leaf pivot pivotAt
  exact exists_congr fun v => and_congr (imp_congr_right fun _ => x.degree v) Iff.rfl

theorem Instance.rules (x : Instance) (r : Rule) (k : Moves) :
    x.system.connects r k ↔ x.problem (mode r) k.cap := by
  have eq : x.system.step r k = Step x.mesh (mode r) k.cap := by
    funext a b
    apply propext
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    cases k
    · exact Iff.rfl
    · exact x.leaf false a b
    · exact x.leaf true a b
  unfold System.connects
  rw [eq]
  exact Iff.rfl

theorem Triangle.Input.rules (x : Triangle.Input) (r : Rule) (k : Moves) :
    x.system.connects r k ↔ x.problem r k.cap := by
  have eq : x.system.step r k = x.step r k.cap := by
    funext a b
    apply propext
    change (x.net r a ∧ x.net r b ∧ NetSpace.exchange a b ∧ _) ↔ _
    cases k <;> simp only [Moves.cap,Triangle.Input.step,Triangle.Input.exchange,
      and_true,and_assoc] <;> exact Iff.rfl
  unfold System.connects
  rw [eq]
  exact Iff.rfl

end
end NetSpace
