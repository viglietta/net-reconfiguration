import Bridge.EmitRelief
import Bridge.EmitPhysical
import Bridge.GuardReady

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding SingleCut GateInit TargetRuntime.BinaryArithmetic
open SectionI SectionI.ReliefSelection SectionC.DyadicBounds
open SectionI.Reg (ratWord lenW lenW_value lenW_polyTime)
open SectionI.Reg4 (normW normW_polyTime normW_ratWord)
open SectionI.ReliefSelection.Programs (epsW epsW_represents epsW_polyTime xiW xiW_represents
  xiW_polyTime precBits precBits_polyTime precBits_length)
open SectionH.FixedSupport
open Calc (Num Vec num add sub mul div)

open SectionC SectionC.HistoryPlan SectionI.Con.RefSem
open SectionI.Reg3 (encodeList_append)
open RationalArea (Q3)
noncomputable section

variable {H : Word → Word} (hp : PolyTime H)

def births (i : Input) (H : Word → Word) :=
  Baseline.relief (N i) (J i) (T i) (lengthOf H i)

def steps (hp : PolyTime H) (rs : List Recipe) (k : Nat) (P : Input → Nat → RPt Rat)
    (hP : ∀ v, Num word (fun i => (P i v).z)) (v : Nat) :
    Num word (fun i => (ptRun ratAp (births i H) k rs (P i) v).z) := by
  induction rs generalizing k P v with
  | nil => exact hP v
  | cons r rs ih =>
    simp only [ptRun_cons]
    let next := fun i => ptStep ratAp (P i) r (births i H k)
    refine ih (k+1) next ?_ v
    intro j
    by_cases e : j = r.address.vertex
    · simp only [next,ptStep,e,ite_true]
      let c := coefficientAt FixedGuardData.coefficients r.coefficient r.swap
      let u := r.address.parent
      exact add (add (add (mul (num c.b0) (hP u.1)) (mul (num c.b1) (hP u.2.1)))
        (mul (num c.b2) (hP u.2.2))) (relief H hp k)
    · simp only [next,ptStep,e,ite_false]
      exact hP _

def referencePoint (hp : PolyTime H) (v : Nat) :
    Vec word (fun i => ⟨(Fib.G4.pt v).1,(Fib.G4.pt v).2,
      Chain.Cuts.fixedHeights (N i) (lengthOf H i) i.2 v⟩) :=
  Calc.vec (num _) (num _) (steps hp FixedGuardData.plan 0 (fun _ => macroPt)
    (fun j => num (macroPt j).z) v)

def fixedList {X : Type} (xs : List X) (p : Input → X → Q3)
    (P : ∀ v, Vec word (fun i => p i v)) :
    Calc word (fun i => points (xs.map (p i))) := by
  induction xs with
  | nil => exact Calc.constant []
  | cons x xs ih => exact Calc.pair (P x) ih

def referenceTail (hp : PolyTime H) :
    Calc word (fun i => points (externalTail fun v => ⟨(Fib.G4.pt v).1,(Fib.G4.pt v).2,
      Chain.Cuts.fixedHeights (N i) (lengthOf H i) i.2 v⟩)) :=
  fixedList (List.range 898) _ (fun j => referencePoint hp (3+j))

def chart (p q : Word → Word) (hp : PolyTime H) (w : Word) :=
  points roots ++ insertion p q w ++ (referenceTail hp).run w

theorem chart_poly {p q : Word → Word} (pp : PolyTime p) (pq : PolyTime q)
    (hp : PolyTime H) : PolyTime (chart p q hp) :=
  cat_poly (cat_poly (const_poly _) (insertion_poly pp pq)) (referenceTail hp).poly

theorem chart_spec (p q : Word → Word) (hp : PolyTime H) (i : Input) {L : Nat}
    (fine : Chain.Precision i.2.problem (lengthOf p i) (lengthOf q i) L) :
    chart p q hp (word i) =
    points ((List.range (901+N i)).map
      (GuardReady.chart i.2 (lengthOf p i) (lengthOf q i) (lengthOf H i))) := by
  rw [chart,(referenceTail hp).spec]
  exact reference_spec i.2 p q fine (fun v => ⟨(Fib.G4.pt v).1,(Fib.G4.pt v).2,
    Chain.Cuts.fixedHeights (N i) (lengthOf H i) i.2 v⟩)

end
end Bridge.Emit.Fixed
