import Bridge.EmitCalc
import Bridge.FixedReference

namespace Bridge.Emit.Fixed
open Complexity ConvexUnfolding SingleCut GateInit TargetRuntime.BinaryArithmetic
open SectionI SectionI.ReliefSelection SectionC.DyadicBounds
open SectionI.Reg (ratWord lenW lenW_value lenW_polyTime)
open SectionI.Reg4 (normW normW_polyTime normW_ratWord)
open SectionI.ReliefSelection.Programs (epsW epsW_represents epsW_polyTime xiW xiW_represents
  xiW_polyTime precBits precBits_polyTime precBits_length)
open SectionH.FixedSupport
open Calc (Num Vec num add sub mul div)

noncomputable section
abbrev Input := Σ n, Instance n
def word (i : Input) := NCLWord.encode i.2
def N (i : Input) := Padded.count i.2.problem
def J (i : Input) := FixedReference.J i.2
def T (i : Input) := Padded.T i.2.problem
def lengthOf (H : Word → Word) (i : Input) := (H (word i)).length

def jWord (w : Word) := quotient (center w) (modulus w)

theorem jWord_poly : PolyTime jWord := div_poly center_poly modulus_poly

theorem jWord_spec (i : Input) : value (jWord (word i)) = J i := by
  rw [word,jWord,quotient_value,center_spec,modulus_spec]
  rfl

def target : Num word (fun i => (T i : Rat)) where
  run w := Q.cast (center w)
  poly := polyTime_comp (g:=Q.cast) Q.cast_poly center_poly
  spec i := by rw [Q.cast_spec,word,center_spec]; rfl

def enlarger : Num word (fun i => (J i : Rat)) where
  run w := Q.cast (jWord w)
  poly := polyTime_comp (g:=Q.cast) Q.cast_poly jWord_poly
  spec i := by rw [Q.cast_spec,jWord_spec]

def squared (k : Nat) : Num word (fun i => baselineFactor k * desired k (J i)) :=
  let eta := div (num nu) (mul (num 64) enlarger)
  mul (num (baselineFactor k))
    (div (add (num (nu*(baselineLoad k:Rat))) eta) (num (baselineLambda k)))

def rounded (k : Nat) : Num word (fun i =>
    SectionC.SourceRounding.floorSqrt (baselineFactor k * desired k (J i)) (baselinePrecision (T i))) where
  run w := Q.round ((squared k).run w) (precBits (center w))
  poly := Q.round_poly (squared k).poly (polyTime_comp (g:=precBits) precBits_polyTime center_poly)
  spec i := by rw [(squared k).spec,Q.round_spec,precBits_length,word,center_spec]; rfl

def coord (k : Nat) : Num word (fun i => Baseline.coord k (J i) (T i)) :=
  mul (rounded k) (num (power 350))

def eps : Num word (fun i => reliefEpsilon (N i) (T i)) where
  run w := normW (epsW (pairWords (lenW (nTotal w)) (center w)))
  poly := polyTime_comp (g:=normW) normW_polyTime (polyTime_comp (g:=epsW) epsW_polyTime
    (pair_poly (polyTime_comp (g:=lenW) lenW_polyTime nTotal_poly) center_poly))
  spec i := by
    have pos : 1 ≤ value (center (word i)) := by
      rw [word,center_spec]
      exact LoadScale.positive _ _ _
    rw [normW_ratWord (epsW_represents _ _ pos),lenW_value,word,nTotal_spec,center_spec]
    rfl

def xi (H : Word → Word) (hp : PolyTime H) : Num word (fun i => reliefParameter (lengthOf H i)) where
  run w := normW (xiW (H w))
  poly := polyTime_comp (g:=normW) normW_polyTime (polyTime_comp (g:=xiW) xiW_polyTime hp)
  spec _ := normW_ratWord (xiW_represents _)

def pow {f : Input → Rat} (F : Num word f) (k : Nat) : Num word (fun i => (f i)^k) := by
  induction k with
  | zero => simp only [Rat.pow_zero]; exact num 1
  | succ k ih => simp only [Rat.pow_succ]; exact mul ih F

def perturb (H : Word → Word) (hp : PolyTime H) (k : Nat) :
    Num word (fun i => pertUnit (reliefParameter (lengthOf H i)) k) := by
  unfold pertUnit
  by_cases h : k < 884
  · simp only [h,ite_true]
    by_cases g : k/68 < 2
    · simp only [g,ite_true]; exact pow (xi H hp) (k+1)
    · simp only [g,ite_false]; exact num 0
  · simp only [h,ite_false]; exact num 0

def relief (H : Word → Word) (hp : PolyTime H) (k : Nat) :
    Num word (fun i => Baseline.relief (N i) (J i) (T i) (lengthOf H i) k) := by
  simp only [Baseline.relief,boxRelief_decomp]
  let base := div (num 1) target
  let r0 := mul base (num (guardUnit k))
  let r1 := add r0 (mul (coord 0) (num (baseUnit 0 k)))
  let r2 := add r1 (mul (coord 1) (num (baseUnit 1 k)))
  let r3 := add r2 (mul (coord 2) (num (baseUnit 2 k)))
  exact add r3 (mul (mul (div base (num (power 768))) eps) (perturb H hp k))

end
end Bridge.Emit.Fixed
