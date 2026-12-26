module
public import ConvexUnfolding.Nets.Canonical.RowWitness
public import ConvexUnfolding.Nets.Canonical.WCoordinateAxis

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

If each named velocity has zero vector coefficient in a pure row, the
row vanishes for every assignment of vectors to those names.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep

def hit (i a : Nat) : Int := if i=a then 1 else 0

def neutral (i j k l a : Nat) (E W : IPt) : Prop := a=0 ∨
  (hit i a-hit j a)*W.2=(hit k a-hit l a)*E.2 ∧ (hit i a-hit j a)*W.1=(hit k a-hit l a)*E.1
instance (i j k l a : Nat) (E W : IPt) : Decidable (neutral i j k l a E W) := by unfold neutral; infer_instance

def zeroKeys (i j k l : Nat) (E W : IPt) := decide (neutral i j k l i E W ∧ neutral i j k l j E W ∧ neutral i j k l k E W ∧ neutral i j k l l E W)

private def form (i j k l : Nat) (E W : IPt) (v : Nat → Point Rat) : Rat :=
  pdet (sub (v i) (v j)) (toQ W)+pdet (toQ E) (sub (v k) (v l))

private theorem all_neutral (i j k l : Nat) (E W : IPt) (h : zeroKeys i j k l E W=true) (a : Nat) : neutral i j k l a E W := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := _root_.of_decide_eq_true h
  by_cases hi : i=a; · exact hi ▸ h₁
  by_cases hj : j=a; · exact hj ▸ h₂
  by_cases hk : k=a; · exact hk ▸ h₃
  by_cases hl : l=a; · exact hl ▸ h₄
  right; simp only [hit,ite_eq_right hi,ite_eq_right hj,ite_eq_right hk,ite_eq_right hl]; grind only

private theorem one_name (i j k l a : Nat) (E W : IPt) (v : Nat → Point Rat) (hz : v 0=(0,0))
    (h : neutral i j k l a E W) : form i j k l E W (fun t => smul (hit t a : Rat) (v a))=0 := by
  rcases h with rfl|⟨hy,hx⟩
  · simp only [form,hz,smul,sub,pdet,Rat.mul_zero,Rat.sub_self,Rat.zero_mul,Rat.add_zero]
  · have x := congrArg (fun u : Int => (u : Rat)) hx
    have y := congrArg (fun u : Int => (u : Rat)) hy
    simp only [Rat.intCast_mul,Rat.intCast_sub] at x y
    have xx := congrArg (fun u : Rat => (v a).2*u) x
    have yy := congrArg (fun u : Rat => (v a).1*u) y
    simp only [form,smul,sub,pdet,toQ]; grind only

private theorem zero_form (i j k l : Nat) (E W : IPt) (v : Nat → Point Rat) (hz : v 0=(0,0)) (h : zeroKeys i j k l E W=true) : form i j k l E W v=0 := by
  let cut (n t : Nat) : Point Rat := if t<n then v t else (0,0)
  have addform (u z : Nat → Point Rat) : form i j k l E W (fun t => add (u t) (z t))=form i j k l E W u+form i j k l E W z := by
    unfold form pdet sub add; grind only
  have step (n t : Nat) : cut (n+1) t=add (cut n t) (smul (hit t n : Rat) (v n)) := by
    by_cases eq : t=n
    · subst t; simp [cut,hit,smul,add,Rat.zero_add]
    · by_cases lt : t<n
      · simp [cut,hit,eq,lt,show t<n+1 by omega,smul,add,Rat.add_zero]
      · simp [cut,hit,eq,lt,show ¬t<n+1 by omega,smul,add,Rat.add_zero]
  have allcut (n : Nat) : form i j k l E W (cut n)=0 := by
    induction n with
    | zero => simp [form,cut,sub,pdet,Rat.sub_self,Rat.mul_zero,Rat.zero_mul,Rat.add_zero]
    | succ n ih =>
      rw [show cut (n+1)=(fun t => add (cut n t) (smul (hit t n : Rat) (v n))) from funext (step n),addform,ih,one_name _ _ _ _ _ _ _ v hz (all_neutral _ _ _ _ _ _ h n),Rat.add_zero]
  let bound := i+j+k+l+1
  simpa only [form,cut,ite_eq_left (show i<bound by dsimp [bound]; omega),ite_eq_left (show j<bound by dsimp [bound]; omega),ite_eq_left (show k<bound by dsimp [bound]; omega),ite_eq_left (show l<bound by dsimp [bound]; omega)] using allcut bound

def idAt (A : List (List Tri3)) (f k : Nat) : Nat :=
  let t := (A.getD (f/64) []).getD (f%64) (0,0,0)
  if k=0 then t.1 else if k=1 then t.2.1 else t.2.2

def rawDiff (a b : IPt) : IPt := (a.1-b.1,a.2-b.2)

def wIntegerPoint (g k : Nat) : IPt := pt (cornerId (fcA g) k)

def neutralRow (idx : Nat → Nat → Nat) (c : Nat) :=
  let a := dA c; let b := dB c; let i := dI c; let j := dJ c; let k := dK c; let n := (k+1)%3
  let f := if dAf c=0 then a else b
  zeroKeys (idx f n) (idx f k) (idx b j) (idx a i)
    (rawDiff (wIntegerPoint f n) (wIntegerPoint f k)) (rawDiff (wIntegerPoint b j) (wIntegerPoint a i))

theorem neutral_row_eq (idx : Nat → Nat → Nat) (c : Nat) (v : Nat → Point Rat) (hz : v 0=(0,0))
    (h : neutralRow idx c=true) : rowC fcA (fun f k => v (idx f k)) c=0 := by
  have subPoint (a b : IPt) : sub (toQ a) (toQ b)=toQ (rawDiff a b) := by
    apply Prod.ext <;> simp only [rawDiff,sub,toQ,Rat.intCast_sub]
  let a := dA c; let b := dB c; let i := dI c; let j := dJ c; let k := dK c; let n := (k+1)%3
  let f := if dAf c=0 then a else b
  have hm := zero_form (idx f n) (idx f k) (idx b j) (idx a i) _ _ v hz h
  change ((if dSg c=1 then 1 else -1) : Rat)*(pdet (sub _ _) (sub _ _)+pdet (sub _ _) (sub _ _))=0
  change form _ _ _ _ _ _ v=0 at hm
  unfold form at hm
  apply Eq.trans ?_ (Rat.mul_zero ((if dSg c=1 then 1 else -1) : Rat))
  apply congrArg (fun z : Rat => ((if dSg c=1 then 1 else -1) : Rat)*z)
  simpa only [cpt,wIntegerPoint,←subPoint] using hm

#print axioms neutral_row_eq
end ConvexUnfolding.SectionJ.Canonical.PureKeys
