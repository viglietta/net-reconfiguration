module

public import ConvexUnfolding.Nets.Obstruction.PolygonBudget
public import ConvexUnfolding.Nets.Obstruction.IntrinsicMetric

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The strict intrinsic angle defect of a spatial vertex ring

Each face is given by its own positive rational development. Consecutive
faces need not already occupy the same planar frame. The common rational
physical section and the genuine spatial dihedral angles determine the
strict defect.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.SectionRing

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionI.Strong.FanOrder (rot cr vsub)
open SectionMetric (ray2 coefficient)
open PolygonAngles (angle angle_eq)
open AngleAddition (Before add)
open AngleComparison (Same halves)

def cut (n O A B : Q3) (q : Triangle Rat) : Triangle Rat :=
  ⟨q.a,ray2 q.a q.b (coefficient n O A),ray2 q.a q.c (coefficient n O B)⟩

theorem cut_positive (n O A B : Q3) (q : Triangle Rat)
    (hA : 0<dot3 n (sub3 A O)) (hB : 0<dot3 n (sub3 B O)) (hq : 0<orient q.a q.b q.c) :
    let t := cut n O A B q; 0<orient t.a t.b t.c := by
  dsimp only [cut]
  rw [SectionMetric.triangle_orientation]
  exact Rat.mul_pos (Rat.mul_pos (Rat.inv_pos.mpr hA) (Rat.inv_pos.mpr hB)) hq

theorem cut_apex (n O A B : Q3) (q : Triangle Rat)
    (hA : 0<dot3 n (sub3 A O)) (hB : 0<dot3 n (sub3 B O)) (hq : 0<orient q.a q.b q.c) :
    let t := cut n O A B q
    Same (angle q.a q.b q.c) (angle t.a t.b t.c) := by
  have ht := cut_positive n O A B q hA hB hq
  dsimp only
  rw [angle_eq _ _ _ hq,angle_eq _ _ _ ht]
  refine ⟨rfl,coefficient n O A*coefficient n O B,Rat.mul_pos (Rat.inv_pos.mpr hA) (Rat.inv_pos.mpr hB),?_⟩
  unfold cut TriangleAngles.interiorAngle TriangleAngles.radial vsub rot cr AngleComparison.scale ray2
  apply Prod.ext <;> dsimp only <;> grind

private theorem base (swap : Bool) (n O A B C : Q3) (q r : Triangle Rat) (hn : sq3 n=1)
    (hA : 0<dot3 n (sub3 A O)) (hB : 0<dot3 n (sub3 B O)) (hC : 0<dot3 n (sub3 C O))
    (hvol : FanCone.signedVolume ⟨O,A,B⟩ C≠0)
    (hl : Develops q ⟨O,A,B⟩) (hr : Develops r ⟨O,B,C⟩)
    (hp : 0<orient q.a q.b q.c) (hq : 0<orient r.a r.b r.c)
    (href : 0<orient (SectionPolygon.chart swap n O B) (SectionPolygon.chart swap n O C) (SectionPolygon.chart swap n O A)) :
    let l := cut n O A B q
    let t := cut n O B C r
    Before (angle (SectionPolygon.chart swap n O B) (SectionPolygon.chart swap n O C) (SectionPolygon.chart swap n O A))
      (add (angle t.b t.c t.a) (angle l.c l.a l.b)) := by
  obtain ⟨c,hc,hy⟩ := IntrinsicMetric.align_right O A B C q.a q.b q.c r.a r.b r.c hl hr hp hq
  obtain ⟨g,h,e⟩ := SectionMetric.developed_section_base swap n O A B C q.a q.b q.c c hn hA hB hC hvol hl hc hp hy href
  have s := SectionMetric.rescale r.a r.b r.c O B C (coefficient n O B) (coefficient n O C) hr
  have u := SectionMetric.rescale q.a q.c c O B C (coefficient n O B) (coefficient n O C) hc
  let t := cut n O B C r
  have ht := cut_positive n O B C r hB hC hq
  have hc' : 0<orient t.b t.c t.a := by
    change 0<orient t.a t.b t.c at ht
    unfold orient at ht ⊢; grind
  have ee := IntrinsicMetric.metric_angle _ _ _ _ _ _ _
    (develops_permute .bca _ _ u) (develops_permute .bca _ _ s) g hc'
  let aligned := cut n O B C (⟨q.a,q.c,c⟩ : Triangle Rat)
  change TriangleAngles.interiorAngle aligned.b aligned.c aligned.a g=TriangleAngles.interiorAngle t.b t.c t.a hc' at ee
  let l := cut n O A B q
  have hleft : 0<orient l.c l.a l.b := h
  change Before (angle _ _ _) (add (angle t.b t.c t.a) (angle l.c l.a l.b))
  rw [angle_eq _ _ _ href,angle_eq _ _ _ hc',angle_eq _ _ _ hleft]
  rw [←ee]; exact e

private theorem cyc (a b c : Point Rat) (h : 0<orient a b c) : 0<orient b c a := by unfold orient at *; grind

theorem strict_defect (swap : Bool) (n O : Q3) (V : Nat → Q3) (q : Nat → Triangle Rat) (k : Nat)
    (hn : sq3 n=1) (wrap : V (k+3)=V 0) (wrap' : V (k+4)=V 1)
    (hh : ∀i, i<k+3 → 0<dot3 n (sub3 (V i) O))
    (hv : ∀i, i<k+3 → FanCone.signedVolume ⟨O,V i,V (i+1)⟩ (V (i+2))≠0)
    (hd : ∀i, i<k+3 → Develops (q i) ⟨O,V i,V (i+1)⟩)
    (hq : ∀i, i<k+3 → 0<orient (q i).a (q i).b (q i).c)
    (hp : ∀i j t, i<j → j<t → t<k+3 → 0<orient (SectionPolygon.chart swap n O (V i))
      (SectionPolygon.chart swap n O (V j)) (SectionPolygon.chart swap n O (V t))) :
    Before (PolygonBudget.total (fun i => angle (q i).a (q i).b (q i).c) (k+3)) (halves 2) := by
  let P := fun i => SectionPolygon.chart swap n O (V i)
  let t := fun i => cut n O (V i) (V (i+1)) (q i)
  let L := fun i => angle (t i).b (t i).c (t i).a
  let R := fun i => angle (t i).c (t i).a (t i).b
  have HH (i : Nat) (hi : i≤k+3) : 0<dot3 n (sub3 (V i) O) := by
    by_cases eq : i=k+3
    · rw [eq,wrap]; exact hh 0 (by omega)
    · exact hh i (by omega)
  have htri (i : Nat) (hi : i<k+3) :
      Same (add (angle (q i).a (q i).b (q i).c) (add (L i) (R i))) (halves 1) := by
    have s := cut_apex n O (V i) (V (i+1)) (q i) (HH i (by omega)) (HH (i+1) (by omega)) (hq i hi)
    have e := PolygonAngles.add_respects s (AngleComparison.same_refl (add (L i) (R i)))
    apply AngleComparison.same_trans _ _ _ e
    rw [←AngleAddition.add_assoc]
    exact PolygonAngles.triple_half _ _ _ (cut_positive _ _ _ _ _ (HH i (by omega)) (HH (i+1) (by omega)) (hq i hi))
  apply PolygonBudget.strict_defect P _ L R k hp htri
  · have hlast := hd (k+2) (by omega)
    have hvol := hv (k+2) (by omega)
    rw [show k+2+1=k+3 by omega,wrap] at hlast hvol
    rw [show k+2+2=k+4 by omega,wrap'] at hvol
    have e := base swap n O (V (k+2)) (V 0) (V 1) (q (k+2)) (q 0) hn (HH _ (by omega))
      (HH _ (by omega)) (HH _ (by omega)) hvol hlast (hd 0 (by omega)) (hq _ (by omega)) (hq 0 (by omega))
      (hp 0 1 (k+2) (by omega) (by omega) (by omega))
    simpa only [L,R,t,P,show k+2+1=k+3 by omega,wrap] using e
  · intro i hi
    exact base swap n O (V i) (V (i+1)) (V (i+2)) (q i) (q (i+1)) hn (HH _ (by omega))
      (HH _ (by omega)) (HH _ (by omega)) (hv i (by omega)) (hd i (by omega)) (hd (i+1) (by omega))
      (hq i (by omega)) (hq (i+1) (by omega)) (cyc _ _ _ (hp i (i+1) (i+2) (by omega) (by omega) (by omega)))
  · have hlast := hd (k+2) (by omega)
    have hvol := hv (k+1) (by omega)
    rw [show k+2+1=k+3 by omega,wrap] at hlast
    rw [show k+1+2=k+3 by omega,wrap] at hvol
    have e := base swap n O (V (k+1)) (V (k+2)) (V 0) (q (k+1)) (q (k+2)) hn (HH _ (by omega))
      (HH _ (by omega)) (HH _ (by omega)) hvol (hd (k+1) (by omega)) hlast (hq _ (by omega)) (hq _ (by omega))
      (cyc _ _ _ (cyc _ _ _ (hp 0 (k+1) (k+2) (by omega) (by omega) (by omega))))
    simpa only [L,R,t,P,show k+2+1=k+3 by omega,wrap] using e

end ConvexUnfolding.SectionJ.SectionRing

#print axioms ConvexUnfolding.SectionJ.SectionRing.strict_defect
