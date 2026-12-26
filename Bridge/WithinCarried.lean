import Bridge.EmitAxes
import ConvexUnfolding.Nets.Canonical.WCarriedContact

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

open RationalTreeDevelopment SectionI.Interface SectionI.TheoremT
open SectionI.PropW.BindData SectionC.DyadicBounds

private theorem w_carried_gap (fc : Nat → Tri3) (a b : Nat) (i j : Fin 3) (q : IPt) (τ C : Rat)
    (ht : wVScale≤τ) (hc : C<1/power 3500)
    (h : 0<isd q (pt (cid fc a i.val)) (pt (cid fc b j.val))) :
    C<side (smul (τ/(denB:Rat)) (toQ q)) (corner (wPhysicalTriangle fc a) i) (corner (wPhysicalTriangle fc b) j) := by
  let D : Rat := denB
  let z := isd q (pt (cid fc a i.val)) (pt (cid fc b j.val))
  have hD : 0<1/D := by decide +kernel
  have hv : 0<wVScale := by decide +kernel
  have ht' : 0≤τ := by grind
  have h1 : (1:Rat)≤(z:Rat) := Rat.intCast_le_intCast.mpr (show (1:Int)≤z by omega)
  have hc' : 1/power 3500≤wVScale*(1/D)*(1/D) := by decide +kernel
  have hm := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt hD)) (Rat.le_of_lt hD)
  have hτ := Rat.mul_nonneg (Rat.mul_nonneg ht' (Rat.le_of_lt hD)) (Rat.le_of_lt hD)
  have hg := Rat.mul_le_mul_of_nonneg_left h1 hτ
  rw [Rat.mul_one] at hg
  rw [← w_carried_int_area]
  change C<τ/D/D*(z:Rat)
  rw [show τ/D/D=τ*(1/D)*(1/D) by simp only [Rat.div_def,Rat.one_mul]]
  grind

theorem coordinate (fc : Nat → Tri3) (n : Nat) (X : Nat → Triangle Rat)
    (U : Nat → Fin 3 → Point Rat) (C Γ : Rat) (hc : CorTF n X (wPhysicalTriangle fc) U (AdmW 4) C Γ)
    (hC : C<1/power 3500) (a b : Nat) (ha : a<n) (hb : b<n)
    (hq : wCoordinateCheck fc a=true) (q : IPt) (vert rev : Bool) (hd : toQ q=wCoordDirection vert rev)
    (h : wStrict fc a b q) :
    Drawing.Apart (X a) (X b) := by
  let w := wBasisShift (wRawTriangle fc a) (wCoordDirection vert rev)
  have hraw : carry (wRawTriangle fc a) w=smul 1 (toQ q) := by
    have hh := (w_coordinate_carry fc a hq vert rev 0).2
    rw [w_carry_shift] at hh
    rw [hd]
    simpa only [smul,Rat.one_mul] using hh
  have hp := w_physical_carry fc a w _ 1 hraw
  apply nine (carry (X a) w)
  intro i j
  apply w_shift_cort n X (wPhysicalTriangle fc) U C Γ hc a b ha hb i j w (w_coordinate_carry fc a hq vert rev i).1
  apply Or.inl
  rw [hp]
  exact w_carried_gap fc a b i j q 1 C (by decide +kernel) hC (h i.val i.isLt j.val j.isLt)

private theorem w_virtual_scale (D t : Rat) (q u v : Point Rat) :
    det (smul (t/D) q) (sub v u)=t*det q (sub (smul (1/D) v) (smul (1/D) u)) := by
  simp only [smul,det,sub,Rat.div_def,Rat.one_mul]
  grind

theorem virtual (n : Nat) (X : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (V : Nat → Nat → Point Rat)
    (C Γ : Rat) (hc : CorTF n X (wPhysicalTriangle fcA) U (AdmW 4) C Γ) (hC : C<1/power 3500)
    (hV : ∀ g k, V g (Fin.val k)=smul (1/(denB:Rat)) (U g k))
    (v : VRow) (hv : v∈vrListA) (ha : v.1<n) (hb : v.2.1<n)
    (hp : wVirtualProfile fcA v v.1 v.2.1=true) (hΓ : Γ<wVScale*vrC V v) :
    Drawing.Apart (X v.1) (X v.2.1) := by
  let q : IPt := (v.2.2.2.2.1,v.2.2.2.2.2.1)
  let w := wVShift v false
  have hg := (Bool.and_eq_true_iff.mp hp).2
  have hraw : carry (wRawTriangle fcA v.1) w=smul wVScale (toQ q) := w_virtual_flat_vector v hv false
  have hvec := w_physical_carry fcA v.1 w (toQ q) wVScale hraw
  apply nine (carry (X v.1) w)
  intro i j
  have had : AdmW 4 (wShiftWeight i w) := w_virtual_weight_admissible v hv false i
  apply w_shift_cort n X (wPhysicalTriangle fcA) U C Γ hc v.1 v.2.1 ha hb i j w had
  have hcell := List.all_eq_true.mp (List.all_eq_true.mp hg _ (List.mem_range.mpr i.isLt)) _ (List.mem_range.mpr j.isLt)
  change (if i.val=v.2.2.1 ∧ j.val=v.2.2.2.1 then
    decide (pt (cid fcA v.1 i.val)=pt (cid fcA v.2.1 j.val)) else
    decide (0<isd q (pt (cid fcA v.1 i.val)) (pt (cid fcA v.2.1 j.val))))=true at hcell
  by_cases he : i.val=v.2.2.1 ∧ j.val=v.2.2.2.1
  · rw [ite_eq_left he,decide_eq_true_eq] at hcell
    apply Or.inr
    constructor
    · rw [w_phys_corner,w_phys_corner]
      exact congrArg FlatBind.flatQ hcell.symm
    · rw [hvec,w_virtual_scale]
      have hrow : det (toQ q) (sub (smul (1/(denB:Rat)) (U v.2.1 j)) (smul (1/(denB:Rat)) (U v.1 i)))=vrC V v := by
        rw [← hV _ j,← hV _ i,he.1,he.2]
        simp only [vrC,vrQ,vrowVal,compRow,det,pdet,sub,toQ,q]
        grind
      rwa [hrow]
  · rw [ite_eq_right he,decide_eq_true_eq] at hcell
    apply Or.inl
    rw [hvec]
    exact w_carried_gap fcA v.1 v.2.1 i j q wVScale C Rat.le_refl hC hcell

end
end Bridge.Forward.Within
