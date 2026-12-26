module

public import ConvexUnfolding.Nets.TheoremT.S6
public import ConvexUnfolding.Nets.Unfoldings.RowPullback

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact transport between physical and uniformly scaled table coordinates
Table positions are d times the physical positions and the table field is the
physical field divided by d. With the same heights, this preserves first-order
strain and D1, while D0 is multiplied by d squared.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalTreeDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionI.Fib

def scaleLayout (d : Rat) (Lay : Nat → Triangle Rat) : Nat → Triangle Rat :=
  fun i => mapTriangle (smul d) (Lay i)

def scaleField (d : Rat) (V : Nat → Fin 3 → Point Rat) : Nat → Fin 3 → Point Rat :=
  fun i k => smul d (V i k)

theorem smul_sub_same (d : Rat) (u v : Point Rat) :
    sub (smul d u) (smul d v)=smul d (sub u v) := by
  unfold smul sub
  apply Prod.ext <;> simp only <;> grind

theorem det_smul_pair (a b : Rat) (u v : Point Rat) :
    det (smul a u) (smul b v)=(a*b)*det u v := by
  unfold det smul
  grind

theorem dot_smul_pair (a b : Rat) (u v : Point Rat) :
    dot (smul a u) (smul b v)=(a*b)*dot u v := by
  unfold dot smul
  grind

theorem sq_smul_factor (d : Rat) (u : Point Rat) : sq (smul d u)=(d*d)*sq u :=
  dot_smul_pair d d u u

theorem carry_scale (d : Rat) (t : Triangle Rat) (w : Rat × Rat × Rat) :
    carry (mapTriangle (smul d) t) w=smul d (carry t w) := by
  unfold carry combination mapTriangle smul
  apply Prod.ext <;> simp only <;> grind

theorem cornerTri_scale (d : Rat) (V : Nat → Fin 3 → Point Rat) (i : Nat) :
    cornerTri (scaleField d V) i=mapTriangle (smul d) (cornerTri V i) := rfl

theorem Dval_scale (d : Rat) (Lay : Nat → Triangle Rat) (f g : Nat) (wa wb wc : Rat × Rat × Rat) :
    Dval (scaleLayout d Lay) f g wa wb wc=(d*d)*Dval Lay f g wa wb wc := by
  simp only [Dval,scaleLayout,carry_scale,smul_sub_same,det_smul_pair]

theorem D1val_scale (a b : Rat) (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (f g : Nat) (wa wb wc : Rat × Rat × Rat) :
    D1val (scaleLayout a Lay) (scaleField b V) f g wa wb wc=(a*b)*D1val Lay V f g wa wb wc := by
  simp only [D1val,scaleLayout,cornerTri_scale,carry_scale,smul_sub_same,det_smul_pair]
  grind

/-- D1 is unchanged between physical positions/fields and their table normalization. -/
theorem D1val_table_scale (d : Rat) (hd : d≠0) (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (f g : Nat) (wa wb wc : Rat × Rat × Rat) :
    D1val (scaleLayout d Lay) (scaleField d⁻¹ V) f g wa wb wc=D1val Lay V f g wa wb wc := by
  rw [D1val_scale,Rat.mul_inv_cancel d hd,Rat.one_mul]

theorem fieldGlued_scale (d : Rat) (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (V : Nat → Fin 3 → Point Rat) (h : FieldGlued F parent left right V) :
    FieldGlued F parent left right (scaleField d V) := by
  intro i hi0 hi
  obtain ⟨ha,hb⟩ := h i hi0 hi
  exact ⟨congrArg (smul d) ha,congrArg (smul d) hb⟩

theorem fieldStrain_table_scale (d κ : Rat) (hd : d≠0) (F : Nat) (Lay : Nat → Triangle Rat)
    (Hgt : Nat → Fin 3 → Rat) (V : Nat → Fin 3 → Point Rat) (h : FieldStrain F Lay Hgt κ V) :
    FieldStrain F (scaleLayout d Lay) Hgt (κ/(d*d)) (scaleField d⁻¹ V) := by
  intro i hi k l
  have hs := h i hi k l
  unfold scaleLayout
  rw [corner_map,corner_map]
  unfold scaleField
  rw [smul_sub_same,smul_sub_same,dot_smul_pair,sq_smul_factor,Rat.mul_inv_cancel d hd]
  have hdd : d*d≠0 := by grind
  have hh := Rat.mul_inv_cancel (d*d) hdd
  rw [Rat.div_def]
  grind

/-- The actual first-order height strain survives physical/table normalization. -/
theorem firstOrder_table_scale (d : Rat) (hd : d≠0) (F : Nat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat)
    (V : Nat → Fin 3 → Point Rat) (h : FirstOrderField F parent left right Lay Hgt V) :
    FirstOrderField F parent left right (scaleLayout d Lay) Hgt (scaleField d⁻¹ V) := by
  refine ⟨fieldGlued_scale _ _ _ _ _ _ h.1,?_⟩
  have hs := fieldStrain_table_scale d 0 hd F Lay Hgt V h.2
  have hz : (0:Rat)/(d*d)=0 := by rw [Rat.div_def]; grind
  rw [hz] at hs
  exact hs

/-- Compose physical/table scaling with the already proved per-face corner transport. -/
theorem D1val_table_permutation (d : Rat) (hd : d≠0) (sig : Nat → CP.P3)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (f g : Nat)
    (hf : CP.Perm3 (sig f)) (hg : CP.Perm3 (sig g)) (wa wb wc : Rat × Rat × Rat) :
    D1val (CP.pX sig (scaleLayout d Lay)) (CP.pV sig (scaleField d⁻¹ V)) f g wa wb wc=
      D1val Lay V f g (CP.place (sig f) wa) (CP.place (sig f) wb) (CP.place (sig g) wc) := by
  rw [CP.D1val_pt sig _ _ f g hf hg,D1val_table_scale d hd]

/-- D0 carries exactly its positive-square scale factor through the same corner transport. -/
theorem Dval_table_permutation (d : Rat) (sig : Nat → CP.P3) (Lay : Nat → Triangle Rat) (f g : Nat)
    (hf : CP.Perm3 (sig f)) (hg : CP.Perm3 (sig g)) (wa wb wc : Rat × Rat × Rat) :
    Dval (CP.pX sig (scaleLayout d Lay)) f g wa wb wc=
      (d*d)*Dval Lay f g (CP.place (sig f) wa) (CP.place (sig f) wb) (CP.place (sig g) wc) := by
  rw [CP.Dval_pt sig _ f g hf hg,Dval_scale]

#print axioms firstOrder_table_scale
#print axioms D1val_table_scale
#print axioms D1val_table_permutation
#print axioms Dval_table_permutation
end ConvexUnfolding.SectionJ.TheoremT
