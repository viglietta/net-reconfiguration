module

public import ConvexUnfolding.Nets.Heights.Localise
public import ConvexUnfolding.Nets.Tables.FieldPhase

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The curvature of an arbitrary ordered face star under a nonsingular affine
change of its footprint, with an affine base height plus a scalar template
relief. Reversing the geometric orientation while keeping the same ordered
list contributes the sign of the determinant.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT

def h1Linear (u v p : Q2) : Q2 :=
  (u.1*p.1 + v.1*p.2, u.2*p.1 + v.2*p.2)

def h1Image (a u v p : Q2) : Q2 := add2 a (h1Linear u v p)

def h1Cov (u v g : Q2) : Q2 :=
  scale2 (det2 u v)⁻¹ (v.2*g.1-u.2*g.2, -v.1*g.1+u.1*g.2)

theorem h1_image_sub (a u v p q : Q2) :
    sub2 (h1Image a u v p) (h1Image a u v q) = h1Linear u v (sub2 p q) := by
  apply Prod.ext <;> simp only [h1Image, add2, h1Linear, sub2] <;> grind

theorem h1_linear_det (u v p q : Q2) :
    det2 (h1Linear u v p) (h1Linear u v q) = det2 u v * det2 p q := by
  simp only [h1Linear, det2]
  grind

theorem h1_cov_dot (u v g p : Q2) (hd : det2 u v ≠ 0) :
    dot2 (h1Cov u v g) (h1Linear u v p) = dot2 g p := by
  calc
    _ = (det2 u v * (det2 u v)⁻¹) * dot2 g p := by
      simp only [dot2, h1Cov, scale2, h1Linear]
      generalize (det2 u v)⁻¹ = inv
      simp only [det2]
      grind
    _ = _ := by rw [Rat.mul_inv_cancel _ hd, Rat.one_mul]

theorem h1_cov_det (u v g h : Q2) (hd : det2 u v ≠ 0) :
    det2 (h1Cov u v g) (h1Cov u v h) = (det2 u v)⁻¹ * det2 g h := by
  calc
    _ = (det2 u v * (det2 u v)⁻¹) * ((det2 u v)⁻¹ * det2 g h) := by
      simp only [h1Cov, scale2]
      generalize (det2 u v)⁻¹ = inv
      simp only [det2]
      grind
    _ = _ := by rw [Rat.mul_inv_cancel _ hd, Rat.one_mul]

theorem h1_affine_gradient (a u v : Q2) (hA : det2 u v ≠ 0) (P : Nat → Q2)
    (H : Nat → Rat) (f : Nat × Nat × Nat) (hF : Nondeg P f) :
    gradient (fun z => h1Image a u v (P z)) H f = h1Cov u v (gradient P H f) := by
  let P' := fun z => h1Image a u v (P z)
  let g := h1Cov u v (gradient P H f)
  have hg (z : Nat) : dot2 g (P' z)-dot2 g (P' f.1) = dot2 (gradient P H f) (sub2 (P z) (P f.1)) := by
    calc
      _ = dot2 g (sub2 (P' z) (P' f.1)) := by simp only [dot2, sub2]; grind
      _ = _ := by rw [show sub2 (P' z) (P' f.1) = _ from h1_image_sub a u v _ _, h1_cov_dot _ _ _ _ hA]
  have hd : Nondeg P' f := by
    unfold Nondeg P'
    rw [h1_image_sub, h1_image_sub, h1_linear_det]
    exact fun h => (Rat.mul_eq_zero.mp h).elim hA hF
  obtain ⟨h1,h2⟩ := gradient_dot P H f hF
  have hb := hg f.2.1
  have hc := hg f.2.2
  exact gradient_affine P' H f hd (H f.1-dot2 g (P' f.1)) g (by grind) (by grind) (by grind)

theorem h1_footprint_curvature (a u v : Q2) (hA : det2 u v ≠ 0)
    (P : Nat → Q2) (H : Nat → Rat) (star : List (Nat × Nat × Nat))
    (hF : ∀ f ∈ star, Nondeg P f) :
    starCurv (fun z => h1Image a u v (P z)) star H =
      (det2 u v)⁻¹ * starCurv P star H := by
  unfold starCurv curvB
  have he : (cycPairs star).map (fun fg =>
      det2 (gradient (fun z => h1Image a u v (P z)) H fg.1)
        (gradient (fun z => h1Image a u v (P z)) H fg.2)) =
      (cycPairs star).map (fun fg =>
        (det2 u v)⁻¹ * det2 (gradient P H fg.1) (gradient P H fg.2)) := by
    apply List.map_congr_left
    intro fg hfg
    obtain ⟨h1,h2⟩ := mem_cycPairs _ _ hfg
    rw [h1_affine_gradient _ _ _ hA P H _ (hF _ h1),
        h1_affine_gradient _ _ _ hA P H _ (hF _ h2), h1_cov_det _ _ _ _ hA]
  rw [he, qsum_map_smul]
  simp only [Rat.div_def]
  grind

theorem h1_affine_height_curvature (P : Nat → Q2) (star : List (Nat × Nat × Nat))
    (hF : ∀ f ∈ star, Nondeg P f) (b : Rat) (g : Q2) (r : Rat) (H : Nat → Rat) :
    starCurv P star (fun z => (b+dot2 g (P z)) + r*H z) = r*r*starCurv P star H := by
  let B := fun z => b+dot2 g (P z)
  let K := fun z => r*H z
  have hflat : ∀ f ∈ star, gradient P B f=g :=
    fun f hf => gradient_affine P B f (hF _ hf) b g rfl rfl rfl
  have hbase := curvSym_flat P star B B g hflat
  have hcross := curvSym_flat P star B K g hflat
  unfold curvSym at hbase hcross
  change curvB P star (fun z => B z+K z) (fun z => B z+K z)=_
  rw [curvB_addL P star B K, curvB_addR P star B B K, curvB_addR P star K B K]
  have hquadratic : curvB P star K K = r*r*starCurv P star H := by
    unfold K starCurv
    rw [curvB_smulL,curvB_smulR]
    grind
  grind only

theorem h1_guard_affine_curvature (a u v : Q2) (hA : det2 u v ≠ 0) (P : Nat → Q2)
    (star : List (Nat × Nat × Nat)) (hF : ∀ f ∈ star, Nondeg P f)
    (b : Rat) (g : Q2) (r : Rat) (H : Nat → Rat) :
    starCurv (fun z => h1Image a u v (P z)) star (fun z => (b+dot2 g (P z))+r*H z) =
      (det2 u v)⁻¹ * (r*r*starCurv P star H) := by
  rw [h1_footprint_curvature _ _ _ hA _ _ _ hF, h1_affine_height_curvature _ _ hF]

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_guard_affine_curvature
