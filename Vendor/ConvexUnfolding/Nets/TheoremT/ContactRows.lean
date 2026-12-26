module

public import ConvexUnfolding.Nets.TheoremT.RigidTransport
public import ConvexUnfolding.Nets.Heights.RowCompiler

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Contact rows as actual first-order determinants
The finite table may use a different globally glued field with the same strain.
At D0=0 its row value agrees with the actual tree field, after the proved table
scaling. Contact geometry and nominal-field identification remain explicit
mathematical premises; no row correctness is inserted into a data structure.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalTreeDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI

theorem orient_scaled (d : Rat) (q : Triangle Rat) :
    orient (mapTriangle (smul d) q).a (mapTriangle (smul d) q).b (mapTriangle (smul d) q).c=
      (d*d)*orient q.a q.b q.c := by
  unfold mapTriangle orient smul
  grind

theorem nondegenerate_scale (d : Rat) (hd : d≠0) (q : Triangle Rat) (hq : Nondegenerate q) :
    Nondegenerate (mapTriangle (smul d) q) := by
  unfold Nondegenerate at *
  rw [orient_scaled]
  grind

/-- A carried contact has zero D0 and a single row determinant as D1. -/
theorem contact_determinants (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (f g : Nat) (wa wb wc : Rat × Rat × Rat)
    (hcontact : carry (Lay g) wc=carry (Lay f) wa) :
    Dval Lay f g wa wb wc=0 ∧
    D1val Lay V f g wa wb wc=det (sub (carry (Lay f) wb) (carry (Lay f) wa))
      (sub (carry (cornerTri V g) wc) (carry (cornerTri V f) wa)) := by
  constructor
  · unfold Dval
    rw [hcontact]
    unfold sub det
    grind
  · unfold D1val
    rw [hcontact]
    unfold sub det
    grind

/-- Exact semantic bridge from the nominal finite contact row to D1. -/
theorem nominal_row_eq_D1 (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (P : Nat → Ext.Q2) (Hgt : Nat → Rat) (nu : Rat) (O : Ext.Q2) (N : Nat) (e : List Bool)
    (f g : Nat) (r : Ext.Row) (wa wb wc : Rat × Rat × Rat)
    (hcontact : carry (Lay g) wc=carry (Lay f) wa)
    (hdirection : sub (carry (Lay f) wb) (carry (Lay f) wa)=r.2.2)
    (hleft : carry (cornerTri V f) wa=Ext.nominalValue P Hgt nu O N e f r.1)
    (hright : carry (cornerTri V g) wc=Ext.nominalValue P Hgt nu O N e g r.2.1) :
    Dval Lay f g wa wb wc=0 ∧ D1val Lay V f g wa wb wc=Ext.rowValue P Hgt nu O N e f g r := by
  obtain ⟨h0,h1⟩ := contact_determinants Lay V f g wa wb wc hcontact
  refine ⟨h0,?_⟩
  rw [h1,hdirection,hleft,hright]
  rfl

/-- The actual field and any globally glued table field have identical zero-D0 rows. -/
theorem D1_table_model_field (d : Rat) (hd : d≠0) (κ : Rat) (F : Nat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat)
    (U W : Nat → Fin 3 → Point Rat)
    (ht : TreeGlued F parent left right Lay) (hn : ∀ i, i<F → Nondegenerate (Lay i))
    (hU : FirstOrderField F parent left right Lay Hgt U)
    (hWg : FieldGlued F parent left right W)
    (hWs : FieldStrain F (scaleLayout d Lay) Hgt κ W)
    (f g : Nat) (hf : f<F) (hg : g<F) (wa wb wc : Rat × Rat × Rat)
    (ha : Bary wa) (hb : Bary wb) (hc : Bary wc) (hzero : Dval Lay f g wa wb wc=0) :
    D1val Lay U f g wa wb wc=D1val (scaleLayout d Lay) W f g wa wb wc := by
  have hUt := firstOrder_table_scale d hd F parent left right Lay Hgt U hU
  have htt : TreeGlued F parent left right (scaleLayout d Lay) := tree_map F parent left right Lay (smul d) ht
  have hnt : ∀ i, i<F → Nondegenerate (scaleLayout d Lay i) := fun i hi => nondegenerate_scale d hd _ (hn i hi)
  have hh := D1_of_scaled F parent left right (scaleLayout d Lay) Hgt κ (scaleField d⁻¹ U) W
    htt hnt hUt hWg hWs f g hf hg wa wb wc ha hb hc
  rw [D1val_table_scale d hd,Dval_scale,hzero,Rat.mul_zero,Rat.mul_zero,Rat.add_zero] at hh
  exact hh

/-- A nominal contact row evaluates the actual physical tree field once its global field binding is proved. -/
theorem actual_nominal_contact_row (d : Rat) (hd : d≠0) (κ : Rat) (F : Nat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat)
    (U W : Nat → Fin 3 → Point Rat)
    (ht : TreeGlued F parent left right Lay) (hn : ∀ i, i<F → Nondegenerate (Lay i))
    (hU : FirstOrderField F parent left right Lay Hgt U)
    (hWg : FieldGlued F parent left right W) (hWs : FieldStrain F (scaleLayout d Lay) Hgt κ W)
    (P : Nat → Ext.Q2) (Htab : Nat → Rat) (nu : Rat) (O : Ext.Q2) (N : Nat) (e : List Bool)
    (f g : Nat) (hf : f<F) (hg : g<F) (r : Ext.Row) (wa wb wc : Rat × Rat × Rat)
    (ha : Bary wa) (hb : Bary wb) (hc : Bary wc)
    (hcontact : carry (scaleLayout d Lay g) wc=carry (scaleLayout d Lay f) wa)
    (hdirection : sub (carry (scaleLayout d Lay f) wb) (carry (scaleLayout d Lay f) wa)=r.2.2)
    (hleft : carry (cornerTri W f) wa=Ext.nominalValue P Htab nu O N e f r.1)
    (hright : carry (cornerTri W g) wc=Ext.nominalValue P Htab nu O N e g r.2.1) :
    Dval Lay f g wa wb wc=0 ∧ D1val Lay U f g wa wb wc=Ext.rowValue P Htab nu O N e f g r := by
  obtain ⟨hz,hr⟩ := nominal_row_eq_D1 (scaleLayout d Lay) W P Htab nu O N e f g r wa wb wc
    hcontact hdirection hleft hright
  rw [Dval_scale] at hz
  have hzero : Dval Lay f g wa wb wc=0 := by grind
  refine ⟨hzero,?_⟩
  rw [D1_table_model_field d hd κ F parent left right Lay Hgt U W ht hn hU hWg hWs f g hf hg
    wa wb wc ha hb hc hzero]
  exact hr

#print axioms nominal_row_eq_D1
#print axioms D1_table_model_field
#print axioms actual_nominal_contact_row
end ConvexUnfolding.SectionJ.TheoremT
