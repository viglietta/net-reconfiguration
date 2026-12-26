module

public import ConvexUnfolding.Nets.Canonical.WHingeGraph
public import ConvexUnfolding.Nets.Canonical.WRecordMetric
public import ConvexUnfolding.Nets.Canonical.WVirtualWeights

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Physical positions and opposite hinge sides of the fixed W layout
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.FlatBind
open ConvexUnfolding.SectionI.PropW.BindData ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

def wPhysicalTriangle (fc : Nat → Tri3) (g : Nat) : Triangle Rat :=
  ⟨wFlatPoint fc g 0,wFlatPoint fc g 1,wFlatPoint fc g 2⟩

theorem w_phys_corner (fc : Nat → Tri3) (g : Nat) (k : Fin 3) :
    corner (wPhysicalTriangle fc g) k=wFlatPoint fc g k := by
  rcases fin3_cases k with rfl|rfl|rfl <;> rfl

theorem w_phys_scale (fc : Nat → Tri3) (g : Nat) (k : Fin 3) :
    wFlatPoint fc g k=smul (1/(denB:Rat)) (cpt fc g k.val) := by
  unfold wFlatPoint flatQ smul cpt toQ cid
  apply Prod.ext <;> simp only [Rat.div_def,Rat.one_mul] <;> grind

theorem w_coord_gap : 1/power 3500≤wVScale/((denB:Rat)*(denB:Rat)) := by decide +kernel

theorem w_orient_scale (c : Rat) (a b d : Point Rat) :
    orient (smul c a) (smul c b) (smul c d)=c*c*orient a b d := by
  unfold orient smul
  grind

theorem w_remaining_val (a b : Fin 3) (h : a≠b) : (remaining a b).val=3-a.val-b.val := by
  rcases fin3_cases a with rfl|rfl|rfl <;> rcases fin3_cases b with rfl|rfl|rfl <;>
    first | exact False.elim (h rfl) | rfl

private theorem w_scaled_signs (u v m : Rat) (hp : 0<m) (h : u*v<0) :
    (0<m*u ∧ m*v<0) ∨ (m*u<0 ∧ 0<m*v) := by
  simp only [Rat.mul_pos_iff_of_pos_left hp,Rat.mul_neg_iff_of_pos_left hp]
  by_cases hu : 0<u
  · exact Or.inl ⟨hu,(Rat.mul_neg_iff_of_pos_left hu).mp h⟩
  · by_cases hv : 0<v
    · exact Or.inr ⟨(Rat.mul_neg_iff_of_pos_right hv).mp h,hv⟩
    · have ha : 0≤ -u := by grind
      have hb : 0≤ -v := by grind
      have hg := Rat.mul_nonneg ha hb
      rw [Rat.neg_mul,Rat.mul_neg,Rat.neg_neg] at hg
      exact False.elim ((Rat.not_le.mpr h) hg)

theorem w_flat_retained_hinge (fc : Nat → Tri3) (listed : Nat → Nat × Nat × Nat) (n root : Nat)
    (index : Nat → Nat) (s : Step) (h : wListedHinge fc listed n root index s=true) (hn : sG s≠sF s)
    (a b c d : Fin 3) (ha : a.val=sKa s) (hb : b.val=sKb s) (hc : c.val=sFa s) (hd : d.val=sFb s) :
    let X := wFlatPoint fc (sG s)
    let Y := wFlatPoint fc (sF s)
    a≠b ∧ c≠d ∧ X a=Y c ∧ X b=Y d ∧ Opposite (X a) (X b) (X (remaining a b)) (Y (remaining c d)) := by
  intro X Y
  simp only [wListedHinge,hn,ite_false,decide_eq_true_eq] at h
  obtain ⟨_,_,_,_,hne,_,_,hcd,hia,hib,hopp⟩ := h
  have hab : a≠b := fun e => hne (ha.symm.trans ((congrArg Fin.val e).trans hb))
  have hcd' : c≠d := fun e => hcd (hc.symm.trans ((congrArg Fin.val e).trans hd))
  refine ⟨hab,hcd',?_,?_,?_⟩
  · dsimp only [X,Y,wFlatPoint]
    rw [ha,hc,hia]
  · dsimp only [X,Y,wFlatPoint]
    rw [hb,hd,hib]
  · dsimp only [X,Y]
    simp only [w_phys_scale,w_orient_scale,Opposite,w_remaining_val a b hab,w_remaining_val c d hcd',ha,hb,hc,hd]
    have hpos : 0<(1/(denB:Rat))*(1/(denB:Rat)) := by decide +kernel
    change orient (cpt fc (sG s) (sKa s)) (cpt fc (sG s) (sKb s)) (cpt fc (sG s) (3-sKa s-sKb s))*_ < 0 at hopp
    exact w_scaled_signs _ _ _ hpos hopp

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_flat_retained_hinge
