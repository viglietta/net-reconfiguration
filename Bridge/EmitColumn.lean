import Bridge.EmitHeight
import Bridge.ChainSchedule
import Bridge.Installed

namespace Bridge.Emit
open Complexity SingleCut ConvexUnfolding GateInit TargetRuntime.BinaryArithmetic
open SectionC.DyadicBounds SectionC.SourcePlacement SectionC.SourceReferenceGradients
open SectionE.RegisteredPairMaps
open SectionF.RegisteredListFold (encodeList dropWord dropWord_polyTime dropWord_spec)
open SectionI.Reg (ratWord mapWith_spec)

variable {n : Nat} {p q L : Word → Word}

def finer (k : Nat) (f : Word → Word) (w : Word) :=
  f w ++ ones k ++ nTotal w ++ nTotal w

theorem finer_poly (k : Nat) (hf : PolyTime L) : PolyTime (finer k L) :=
  cat_poly (cat_poly (cat_poly hf (const_poly _)) nTotal_poly) nTotal_poly

theorem finer_spec (k : Nat) (f : Word → Word) (I : Instance n) :
    (finer k f (NCLWord.encode I)).length =
      (f (NCLWord.encode I)).length + k + 2*Padded.count I.problem := by
  simp only [finer,List.length_append,ones_length,nTotal_spec]
  omega

theorem precision (I : Instance n) (f : Word → Word) :
    Chain.Precision I.problem (finer 1000 (finer 26 f) (NCLWord.encode I)).length
      (finer 26 f (NCLWord.encode I)).length (f (NCLWord.encode I)).length := by
  constructor
  · exact Installed.two I
  · exact Nat.le_of_eq (finer_spec 1000 (finer 26 f) I).symm
  · exact Nat.le_of_eq (finer_spec 26 f I).symm

def factor (q : Word) := Q.sub (ratWord 1) (Q.dyadic q)

theorem factor_poly : PolyTime factor := Q.sub_poly (const_poly _) Q.dyadic_poly

theorem factor_spec (q : Word) : factor q = ratWord (Chain.Patch.scale q.length) := by
  rw [factor,Q.dyadic_spec,Q.sub_spec]
  rfl

def column (p q : Word → Word) (w : Word) :=
  draw (p w) (factor (q w)) (provisional p w)

theorem column_poly (hp : PolyTime p) (hq : PolyTime q) : PolyTime (column p q) :=
  draw_poly hp (polyTime_comp (g:=factor) factor_poly hq) (provisional_poly hp)

theorem column_spec (I : Instance n) (p q : Word → Word) {b : Nat}
    (fine : Chain.Precision I.problem (p (NCLWord.encode I)).length (q (NCLWord.encode I)).length b) :
    column p q (NCLWord.encode I) =
      samples (Chain.samples I.problem (p (NCLWord.encode I)).length
        (Chain.Patch.scale (q (NCLWord.encode I)).length)) := by
  rw [column,provisional_spec,factor_spec,draw_spec]
  · rfl
  · intro x hx e
    have lo := (Chain.budget I.problem (p:=(p (NCLWord.encode I)).length)
      fine.two (by have := fine.fine; omega)).2.1 x hx
    rw [e,Rat.zero_mul] at lo
    have := radius_pos (p (NCLWord.encode I)).length
    grind only

def line (p q : Word → Word) (w : Word) := pairWords (sample (rootY,0)) (column p q w)

theorem line_poly (hp : PolyTime p) (hq : PolyTime q) : PolyTime (line p q) :=
  pair_poly (const_poly _) (column_poly hp hq)

theorem line_spec (I : Instance n) (p q : Word → Word) {b : Nat}
    (fine : Chain.Precision I.problem (p (NCLWord.encode I)).length (q (NCLWord.encode I)).length b) :
    line p q (NCLWord.encode I) =
      samples (Chain.Patch.line I.problem (p (NCLWord.encode I)).length
        (q (NCLWord.encode I)).length) := by
  rw [line,column_spec I p q fine]
  rfl

end Bridge.Emit
