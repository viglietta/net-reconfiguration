module

public import ConvexUnfolding.Nets.Tables.SlotLinear
public import ConvexUnfolding.Nets.PropW.FaceAlgebra

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Additive stability of the literal nominal hinge update

The propagated Killing coefficients enter each hinge update additively.
Consequently a height perturbation accumulates local strain errors along
the propagation, without multiplying the previous coefficient error.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Registered

def killingValue (ff : Rat × Q2) (p : Q2) : Q2 :=
  add2 ff.2 (scale2 ff.1 (J2 p))

def coefficientDistance (a b : Rat × Q2) : Rat :=
  (a.1-b.1).abs+n1 (sub2 a.2 b.2)

theorem coefficientDistance_nonneg (a b : Rat × Q2) : 0≤coefficientDistance a b := by
  have := abs_nonneg' (a.1-b.1)
  have := n1_nonneg (sub2 a.2 b.2)
  unfold coefficientDistance
  grind

theorem coefficientDistance_self (a : Rat × Q2) : coefficientDistance a a=0 := by
  simp only [coefficientDistance,sub2,n1,Rat.sub_self,Rat.abs_zero,Rat.add_zero]

theorem n1_J (p : Q2) : n1 (J2 p)=n1 p := by
  simp only [n1,J2,Rat.abs_neg]
  grind

theorem n1_add2 (a b : Q2) : n1 (add2 a b)≤n1 a+n1 b := n1_add_le a b

theorem n1_sub2 (a b : Q2) : n1 (sub2 a b)≤n1 a+n1 b := n1_sub_le a b

theorem n1_scale2 (s : Rat) (p : Q2) : n1 (scale2 s p)≤s.abs*n1 p := n1_smul_le s p

theorem coefficientDistance_add (a b c d : Rat × Q2) :
    coefficientDistance (slotAdd a c) (slotAdd b d)≤
      coefficientDistance a b+coefficientDistance c d := by
  have e1 : (a.1+c.1)-(b.1+d.1)=(a.1-b.1)+(c.1-d.1) := by grind
  have e2 : sub2 (add2 a.2 c.2) (add2 b.2 d.2)=
      add2 (sub2 a.2 b.2) (sub2 c.2 d.2) := by
    apply Prod.ext <;> simp only [add2,sub2] <;> grind
  unfold coefficientDistance slotAdd
  rw [e1,e2]
  have := abs_add_le (a.1-b.1) (c.1-d.1)
  have := n1_add2 (sub2 a.2 b.2) (sub2 c.2 d.2)
  grind

theorem newField_killing (ff : Rat × Q2) (lp : Nat → Q2)
    (gab : Nat × Nat × Nat)
    (he : dot2 (sub2 (lp gab.2.2) (lp gab.2.1))
      (sub2 (lp gab.2.2) (lp gab.2.1))≠0) :
    newField (killingValue ff) (fun _ _ => (0,0)) lp gab=ff := by
  have hd := Rat.mul_inv_cancel _ he
  generalize hpa : lp gab.2.1=pa at he hd ⊢
  generalize hpb : lp gab.2.2=pb at he hd ⊢
  have hw : sub2 (sub2 (killingValue ff pb) (killingValue ff pa)) (0,0)=
      scale2 ff.1 (J2 (sub2 pb pa)) := by
    apply Prod.ext <;> simp only [killingValue,add2,scale2,J2,sub2] <;> grind
  have ho : dot2 (sub2 (sub2 (killingValue ff pb) (killingValue ff pa)) (0,0))
      (J2 (sub2 pb pa))/dot2 (sub2 pb pa) (sub2 pb pa)=ff.1 := by
    rw [hw]
    have hn : dot2 (scale2 ff.1 (J2 (sub2 pb pa))) (J2 (sub2 pb pa))=
        ff.1*dot2 (sub2 pb pa) (sub2 pb pa) := by
      simp only [dot2,scale2,J2,sub2]
      grind
    rw [hn,Rat.div_def,Rat.mul_assoc,hd,Rat.mul_one]
  unfold newField
  rw [hpa,hpb,ho]
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> simp only [killingValue,add2,sub2,scale2] <;> grind

theorem newField_split (cs : Nat → Q2 → Q2) (f : Nat) (ff : Rat × Q2)
    (lp : Nat → Q2) (gab : Nat × Nat × Nat)
    (he : dot2 (sub2 (lp gab.2.2) (lp gab.2.1))
      (sub2 (lp gab.2.2) (lp gab.2.1))≠0) :
    newField (fun p => add2 (cs f p) (killingValue ff p)) cs lp gab=
      slotAdd (newField (cs f) cs lp gab) ff := by
  have hc : (fun q p => add2 (cs q p) (0,0))=cs := by
    funext q p
    apply Prod.ext <;> simp only [add2,Rat.add_zero]
  have hh := newField_add (cs f) (killingValue ff) cs (fun _ _ => (0,0)) lp gab
  rw [hc,newField_killing ff lp gab he] at hh
  exact hh

theorem newField_cap_bound (cs ds : Nat → Q2 → Q2) (f : Nat)
    (lp : Nat → Q2) (gab : Nat × Nat × Nat) (E P D : Rat)
    (hE : 0≤E) (hP : 0≤P) (hD : 0≤D)
    (ha : n1 (sub2 (cs f (lp gab.2.1)) (ds f (lp gab.2.1)))≤E)
    (hb : n1 (sub2 (cs f (lp gab.2.2)) (ds f (lp gab.2.2)))≤E)
    (hga : n1 (sub2 (cs gab.1 (lp gab.2.1)) (ds gab.1 (lp gab.2.1)))≤E)
    (hge : n1 (sub2 (cs gab.1 (sub2 (lp gab.2.2) (lp gab.2.1)))
      (ds gab.1 (sub2 (lp gab.2.2) (lp gab.2.1))))≤E)
    (hpa : n1 (lp gab.2.1)≤P)
    (hed : n1 (sub2 (lp gab.2.2) (lp gab.2.1))≤P)
    (hinv : (dot2 (sub2 (lp gab.2.2) (lp gab.2.1))
      (sub2 (lp gab.2.2) (lp gab.2.1)))⁻¹.abs≤D) :
    coefficientDistance (newField (cs f) cs lp gab) (newField (ds f) ds lp gab)≤
      (2+3*P*D*(1+P))*E := by
  let pa := lp gab.2.1
  let ed := sub2 (lp gab.2.2) pa
  let wa := sub2 (sub2 (cs f (lp gab.2.2)) (cs f pa)) (cs gab.1 ed)
  let wb := sub2 (sub2 (ds f (lp gab.2.2)) (ds f pa)) (ds gab.1 ed)
  let oa := dot2 wa (J2 ed)/dot2 ed ed
  let ob := dot2 wb (J2 ed)/dot2 ed ed
  have hw : n1 (sub2 wa wb)≤3*E := by
    have heq : sub2 wa wb=
        sub2 (sub2 (sub2 (cs f (lp gab.2.2)) (ds f (lp gab.2.2)))
          (sub2 (cs f pa) (ds f pa))) (sub2 (cs gab.1 ed) (ds gab.1 ed)) := by
      apply Prod.ext <;> simp only [wa,wb,sub2] <;> grind
    rw [heq]
    have h1 := n1_sub2 (sub2 (cs f (lp gab.2.2)) (ds f (lp gab.2.2)))
      (sub2 (cs f pa) (ds f pa))
    have h2 := n1_sub2 (sub2 (sub2 (cs f (lp gab.2.2)) (ds f (lp gab.2.2)))
      (sub2 (cs f pa) (ds f pa))) (sub2 (cs gab.1 ed) (ds gab.1 ed))
    grind
  have ho : (oa-ob).abs≤3*E*P*D := by
    have heq : oa-ob=dot2 (sub2 wa wb) (J2 ed)*(dot2 ed ed)⁻¹ := by
      simp only [oa,ob,Rat.div_def,sub2,dot2]
      grind
    rw [heq]
    exact abs_mul_le_of _ _ _ _ (abs_pdot_le_of (sub2 wa wb) (J2 ed) (3*E) P hw
      (by rw [n1_J]; exact hed)) hinv
  have ht : n1 (sub2
      (sub2 (sub2 (cs f pa) (cs gab.1 pa)) (scale2 oa (J2 pa)))
      (sub2 (sub2 (ds f pa) (ds gab.1 pa)) (scale2 ob (J2 pa))))≤
        2*E+(3*E*P*D)*P := by
    have heq : sub2
      (sub2 (sub2 (cs f pa) (cs gab.1 pa)) (scale2 oa (J2 pa)))
      (sub2 (sub2 (ds f pa) (ds gab.1 pa)) (scale2 ob (J2 pa)))=
        sub2 (sub2 (sub2 (cs f pa) (ds f pa)) (sub2 (cs gab.1 pa) (ds gab.1 pa)))
          (scale2 (oa-ob) (J2 pa)) := by
      apply Prod.ext <;> simp only [sub2,scale2] <;> grind
    rw [heq]
    have h1 := n1_sub2 (sub2 (cs f pa) (ds f pa)) (sub2 (cs gab.1 pa) (ds gab.1 pa))
    have h2 := n1_smul_le_of (oa-ob) (J2 pa) (3*E*P*D) P ho (by rw [n1_J]; exact hpa)
    change n1 (scale2 (oa-ob) (J2 pa))≤3*E*P*D*P at h2
    have h3 := n1_sub2 (sub2 (sub2 (cs f pa) (ds f pa)) (sub2 (cs gab.1 pa) (ds gab.1 pa)))
      (scale2 (oa-ob) (J2 pa))
    grind
  change (oa-ob).abs+n1 (sub2
      (sub2 (sub2 (cs f pa) (cs gab.1 pa)) (scale2 oa (J2 pa)))
      (sub2 (sub2 (ds f pa) (ds gab.1 pa)) (scale2 ob (J2 pa))))≤_
  grind

theorem newField_additive_bound (cs ds : Nat → Q2 → Q2) (f : Nat)
    (a b : Rat × Q2) (lp : Nat → Q2) (gab : Nat × Nat × Nat) (M E : Rat)
    (he : dot2 (sub2 (lp gab.2.2) (lp gab.2.1))
      (sub2 (lp gab.2.2) (lp gab.2.1))≠0)
    (hm : coefficientDistance a b≤M)
    (hc : coefficientDistance (newField (cs f) cs lp gab)
      (newField (ds f) ds lp gab)≤E) :
    coefficientDistance
      (newField (fun p => add2 (cs f p) (killingValue a p)) cs lp gab)
      (newField (fun p => add2 (ds f p) (killingValue b p)) ds lp gab)≤M+E := by
  rw [newField_split cs f a lp gab he,newField_split ds f b lp gab he]
  have h := coefficientDistance_add (newField (cs f) cs lp gab)
    (newField (ds f) ds lp gab) a b
  grind

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.newField_split
#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.newField_cap_bound
