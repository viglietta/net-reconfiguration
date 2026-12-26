module

public import ConvexUnfolding.Nets.Tables.H1PhysicalScores
public import ConvexUnfolding.Nets.Tables.H1SectorBoundary
public import ConvexUnfolding.Nets.Tables.H1EdgeReserve

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The checked ancestor and sector scores equal the signed holonomy sums on
the corresponding cut forest. The root contribution vanishes at the exact
endpoint. Translating the endpoint onto the cut adds its squared edge length
times the subtree curvature mass times the translation parameter.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.H1Cert ConvexUnfolding.SectionI.Fib

private theorem h1_filter_lsum (l : List Nat) (P : Nat → Prop) [DecidablePred P]
    (g f : Nat → Rat) (t : Rat) (h : ∀ z∈l, (if P z then t*g z else 0)=f z) :
    t*Hol.lsum (l.filter fun z => decide (P z)) g = (l.map f).sum := by
  induction l with
  | nil => simp [Hol.lsum,Rat.mul_zero,Rat.zero_add]
  | cons a l ih =>
    have ha := h a (by simp)
    have hrest := ih (fun z hz => h z (List.mem_cons_of_mem a hz))
    by_cases hp : P a <;> simp [hp] at ha
    · rw [List.filter_cons_of_pos (p:=fun z => decide (P z)) (by simpa using hp)]
      simp only [Hol.lsum_cons,List.map_cons,List.sum_cons,Rat.mul_add,ha,hrest]
    · rw [List.filter_cons_of_neg (p:=fun z => decide (P z)) (by simpa using hp)]
      simp only [List.map_cons,List.sum_cons,←ha,Rat.zero_add,hrest]

theorem h1_edge_score_q (p : Nat → Point Rat) (u : Nat → Nat → Point Rat) (par : Nat → Nat)
    (eps : Rat) (x y : Nat) :
    let k := fun z => eps*Hol.kap p u h1LeftFace z (h1Neighbours z)
    eps*Hol.qS p u h1LeftFace h1Neighbours (h1Subtree par x) (sub (p y) (p x)) (p x) =
      h1PhysicalScore p k x y 1 (Anc par x) := by
  classical
  intro k
  unfold Hol.qS h1Subtree h1PhysicalScore
  apply h1_filter_lsum
  intro z _
  by_cases he : z=x
  · subst z
    by_cases h : Anc par x x <;> simp [h,k,dot,sub,Ext.dot2,Ext.sub2,Rat.sub_self,Rat.zero_add,Rat.mul_zero]
  · by_cases h : Anc par x z <;> simp [h,he,k,dot,sub,Ext.dot2,Ext.sub2] <;> grind

theorem h1_hub_score_q (p : Nat → Point Rat) (u : Nat → Nat → Point Rat) (par : Nat → Nat)
    (eps : Rat) (s y : Nat) (sgn : Int) :
    let k := fun z => eps*Hol.kap p u h1LeftFace z (h1Neighbours z)
    ((sgn : Rat)*eps)*Hol.qS p u h1LeftFace h1Neighbours (h1Sector par s) (sub (p y) (p 3)) (p 3) =
      h1PhysicalScore p k 3 y sgn (Sec par s) := by
  classical
  intro k
  unfold Hol.qS h1Sector h1PhysicalScore
  apply h1_filter_lsum
  intro z _
  by_cases h : Sec par s z <;> simp [h,k,dot,sub,Ext.dot2,Ext.sub2] <;> grind

theorem h1_hub_jump_score (N : Nat) (m : List Bool) (j : Nat) (hj : j<13)
    (par : Nat → Nat) (hf : IsRimForest par) (hc : GuardCut N m j par) (s : Nat)
    (hpar : arcB (par 3) = !(s==1))
    (p : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (hglue : ∀ z, IsHelper z → ∀ w ∈ h1Neighbours z, KeptM N m (guardLabel N j z) (guardLabel N j w) →
      u (h1LeftFace z w) z = u (h1LeftFace w z) z ∧ u (h1LeftFace z w) w = u (h1LeftFace w z) w)
    (hcomp : ∀ z, IsHelper z → ∀ w ∈ h1Neighbours z, IsHelper w → Hol.EdgeCompat p u h1LeftFace z w)
    (eps : Rat) (y : Nat) :
    let sgn : Int := if s==1 then -1 else 1
    eps*det (sub (p y) (p 3)) (sub (u 38 3) (u 2 3)) =
      h1PhysicalScore p (fun z => eps*Hol.kap p u h1LeftFace z (h1Neighbours z)) 3 y sgn (Sec par s) := by
  intro sgn
  let e := sub (p y) (p 3)
  have h := h1_sector_holonomy N m j hj par hf hc s hpar p u hglue hcomp e
  rw [h1_arc_telescope] at h
  rw [←h1_hub_score_q p u par eps s y sgn,←h]
  cases hs : (s==1) <;> simp [sgn,hs,e] <;> grind

theorem h1_shift_q (p : Nat → Point Rat) (u : Nat → Nat → Point Rat) (S : List Nat)
    (x y : Nat) (lam eps : Rat) :
    let e := sub (p y) (p x)
    let mass := Hol.lsum S (fun z => eps*Hol.kap p u h1LeftFace z (h1Neighbours z))
    eps*Hol.qS p u h1LeftFace h1Neighbours S e (Hol.ept (p x) (p y) lam) =
      eps*Hol.qS p u h1LeftFace h1Neighbours S e (p x)+lam*sq e*mass := by
  intro e mass
  dsimp only [mass]
  unfold Hol.qS
  induction S with
  | nil => simp [Hol.lsum,Rat.mul_zero,Rat.zero_add]
  | cons a S ih =>
    have heq : dot e (sub (Hol.ept (p x) (p y) lam) (p a)) =
        dot e (sub (p x) (p a))+lam*sq e := by
      simp only [e,Hol.ept,sq,dot,sub]
      grind
    simp only [Hol.lsum_cons,Rat.mul_add,heq] at ih ⊢
    grind only

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_hub_jump_score
#print axioms ConvexUnfolding.SectionJ.Registered.h1_shift_q
