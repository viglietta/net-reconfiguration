module

public import ConvexUnfolding.Nets.TheoremT.TableScale

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Rigid-motion and reflection transport of reference comparisons
Orientation-preserving motions preserve D0/D1. Reflection reverses both signs.
The field is transformed by the linear part of the spatial motion.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalTreeDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT

def affinePoint (c b : Point Rat) (p : Point Rat) : Point Rat := add (cmul c p) b

def affineLayout (c b : Point Rat) (Lay : Nat → Triangle Rat) : Nat → Triangle Rat :=
  fun i => mapTriangle (affinePoint c b) (Lay i)

def rotateField (c : Point Rat) (V : Nat → Fin 3 → Point Rat) : Nat → Fin 3 → Point Rat :=
  fun i k => cmul c (V i k)

def mirrorField (V : Nat → Fin 3 → Point Rat) : Nat → Fin 3 → Point Rat :=
  fun i k => mirrorPt (V i k)

theorem cmul_sub_same (c u v : Point Rat) : sub (cmul c u) (cmul c v)=cmul c (sub u v) := by
  unfold sub cmul hinge
  apply Prod.ext <;> simp only <;> grind

theorem affine_sub (c b u v : Point Rat) : sub (affinePoint c b u) (affinePoint c b v)=cmul c (sub u v) := by
  unfold affinePoint sub add cmul hinge
  apply Prod.ext <;> simp only <;> grind

theorem dot_cmul_pair (c u v : Point Rat) : dot (cmul c u) (cmul c v)=sq c*dot u v := by
  unfold sq dot cmul hinge
  grind

theorem det_cmul_pair (c u v : Point Rat) : det (cmul c u) (cmul c v)=sq c*det u v := by
  unfold det sq dot cmul hinge
  grind

theorem carry_cmul (c : Point Rat) (t : Triangle Rat) (w : Rat × Rat × Rat) :
    carry (mapTriangle (cmul c) t) w=cmul c (carry t w) := by
  unfold carry combination mapTriangle cmul hinge
  apply Prod.ext <;> simp only <;> grind

theorem carry_affine (c b : Point Rat) (t : Triangle Rat) (w : Rat × Rat × Rat) (hw : Bary w) :
    carry (mapTriangle (affinePoint c b) t) w=affinePoint c b (carry t w) := by
  unfold carry combination mapTriangle affinePoint cmul hinge add
  unfold Bary at hw
  apply Prod.ext <;> simp only <;> grind

theorem cornerTri_rotate (c : Point Rat) (V : Nat → Fin 3 → Point Rat) (i : Nat) :
    cornerTri (rotateField c V) i=mapTriangle (cmul c) (cornerTri V i) := rfl

theorem Dval_affine (c b : Point Rat) (Lay : Nat → Triangle Rat) (f g : Nat)
    (wa wb wc : Rat × Rat × Rat) (ha : Bary wa) (hb : Bary wb) (hc : Bary wc) :
    Dval (affineLayout c b Lay) f g wa wb wc=sq c*Dval Lay f g wa wb wc := by
  simp only [Dval,affineLayout,carry_affine c b _ wa ha,carry_affine c b _ wb hb,
    carry_affine c b _ wc hc,affine_sub,det_cmul_pair]

theorem D1val_affine (c b : Point Rat) (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (f g : Nat) (wa wb wc : Rat × Rat × Rat) (ha : Bary wa) (hb : Bary wb) (hc : Bary wc) :
    D1val (affineLayout c b Lay) (rotateField c V) f g wa wb wc=sq c*D1val Lay V f g wa wb wc := by
  simp only [D1val,affineLayout,cornerTri_rotate,carry_cmul,carry_affine c b _ wa ha,
    carry_affine c b _ wb hb,carry_affine c b _ wc hc,affine_sub,cmul_sub_same,det_cmul_pair]
  grind

theorem Dval_rigid (c b : Point Rat) (hs : sq c=1) (Lay : Nat → Triangle Rat) (f g : Nat)
    (wa wb wc : Rat × Rat × Rat) (ha : Bary wa) (hb : Bary wb) (hc : Bary wc) :
    Dval (affineLayout c b Lay) f g wa wb wc=Dval Lay f g wa wb wc := by
  rw [Dval_affine c b Lay f g wa wb wc ha hb hc,hs,Rat.one_mul]

theorem D1val_rigid (c b : Point Rat) (hs : sq c=1) (Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Point Rat) (f g : Nat) (wa wb wc : Rat × Rat × Rat)
    (ha : Bary wa) (hb : Bary wb) (hc : Bary wc) :
    D1val (affineLayout c b Lay) (rotateField c V) f g wa wb wc=D1val Lay V f g wa wb wc := by
  rw [D1val_affine c b Lay V f g wa wb wc ha hb hc,hs,Rat.one_mul]

theorem fieldGlued_rotate (c : Point Rat) (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (V : Nat → Fin 3 → Point Rat) (h : FieldGlued F parent left right V) :
    FieldGlued F parent left right (rotateField c V) := by
  intro i hi0 hi
  obtain ⟨ha,hb⟩ := h i hi0 hi
  exact ⟨congrArg (cmul c) ha,congrArg (cmul c) hb⟩

theorem fieldStrain_rigid (c b : Point Rat) (hs : sq c=1) (κ : Rat) (F : Nat)
    (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat) (V : Nat → Fin 3 → Point Rat)
    (h : FieldStrain F Lay Hgt κ V) :
    FieldStrain F (affineLayout c b Lay) Hgt κ (rotateField c V) := by
  intro i hi k l
  have he := h i hi k l
  unfold affineLayout
  rw [corner_map,corner_map]
  unfold rotateField
  rw [affine_sub,cmul_sub_same,dot_cmul_pair,sq_cmul,hs,Rat.one_mul,Rat.one_mul]
  exact he

theorem firstOrder_rigid (c b : Point Rat) (hs : sq c=1) (F : Nat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat)
    (V : Nat → Fin 3 → Point Rat) (h : FirstOrderField F parent left right Lay Hgt V) :
    FirstOrderField F parent left right (affineLayout c b Lay) Hgt (rotateField c V) :=
  ⟨fieldGlued_rotate c F parent left right V h.1,fieldStrain_rigid c b hs 0 F Lay Hgt V h.2⟩

theorem mirror_sub_same (u v : Point Rat) : sub (mirrorPt u) (mirrorPt v)=mirrorPt (sub u v) := by
  unfold sub mirrorPt
  apply Prod.ext <;> simp only <;> grind

theorem cornerTri_mirror (V : Nat → Fin 3 → Point Rat) (i : Nat) :
    cornerTri (mirrorField V) i=mapTriangle mirrorPt (cornerTri V i) := rfl

theorem D1val_mirror (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (f g : Nat)
    (wa wb wc : Rat × Rat × Rat) :
    D1val (mirrorDev Lay) (mirrorField V) f g wa wb wc= -D1val Lay V f g wa wb wc := by
  simp only [D1val,mirrorDev,cornerTri_mirror,carry_mirror,mirror_sub_same]
  have h1 := conjP_det (sub (carry (cornerTri V f) wb) (carry (cornerTri V f) wa))
    (sub (carry (Lay g) wc) (carry (Lay f) wa))
  have h2 := conjP_det (sub (carry (Lay f) wb) (carry (Lay f) wa))
    (sub (carry (cornerTri V g) wc) (carry (cornerTri V f) wa))
  change _ + _ = -(_ + _)
  change det (mirrorPt _) (mirrorPt _)= -det _ _ at h1 h2
  rw [h1,h2]
  grind

theorem firstOrder_mirror (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (Lay : Nat → Triangle Rat) (Hgt : Nat → Fin 3 → Rat) (V : Nat → Fin 3 → Point Rat)
    (h : FirstOrderField F parent left right Lay Hgt V) :
    FirstOrderField F parent left right (mirrorDev Lay) Hgt (mirrorField V) := by
  refine ⟨?_,?_⟩
  · intro i hi0 hi
    obtain ⟨ha,hb⟩ := h.1 i hi0 hi
    exact ⟨congrArg mirrorPt ha,congrArg mirrorPt hb⟩
  · intro i hi k l
    have he := h.2 i hi k l
    unfold mirrorDev
    rw [corner_map,corner_map]
    unfold mirrorField
    rw [mirror_sub_same,mirror_sub_same]
    have hh := conjP_dot (sub (corner (Lay i) l) (corner (Lay i) k)) (sub (V i l) (V i k))
    change dot (mirrorPt _) (mirrorPt _)=_ at hh
    rw [hh]
    simp only [Rat.zero_mul,Rat.add_zero] at he ⊢
    exact he

#print axioms D1val_rigid
#print axioms D1val_mirror
#print axioms firstOrder_rigid
#print axioms firstOrder_mirror
end ConvexUnfolding.SectionJ.TheoremT
