module

public import ConvexUnfolding.Nets.TheoremT.FirstOrder
public import ConvexUnfolding.Nets.Fibers.CutTree

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The per-face gradient decomposition required by source curvature

A field with the height strain differs on each nondegenerate face from
one-half of the gradient tensor by an infinitesimal rigid motion. This
supplies the decomposition used by Hol.kap_gradient and KP.kap_scan.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Fib

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.TheoremT

def gradientModel (g p : Point Rat) : Point Rat := smul (dot g p/2) g

theorem gradientModel_sub (g p q : Point Rat) :
    sub (gradientModel g q) (gradientModel g p)=smul (dot g (sub q p)/2) g := by
  apply Prod.ext <;> simp only [gradientModel,sub,smul,dot] <;> grind

theorem gradientModel_strain (g p q : Point Rat) (a b : Rat)
    (hg : dot g (sub q p)=b-a) :
    2*dot (sub q p) (sub (gradientModel g q) (gradientModel g p))=(b-a)*(b-a) := by
  rw [gradientModel_sub]
  simp only [dot,sub,smul] at hg ⊢
  grind

def strainRotation (t : Triangle Rat) (U : Fin 3 → Point Rat) (g : Point Rat) : Rat :=
  omegaOf t.a t.b (sub (U 0) (gradientModel g t.a)) (sub (U 1) (gradientModel g t.b))

theorem face_strain_difference (t : Triangle Rat) (U : Fin 3 → Point Rat) (H : Fin 3 → Rat)
    (g : Point Rat) (hnd : Nondegenerate t)
    (hs : ∀ k l, 2*dot (sub (corner t l) (corner t k)) (sub (U l) (U k))=(H l-H k)*(H l-H k))
    (hg : ∀ k l, dot g (sub (corner t l) (corner t k))=H l-H k) (k l : Fin 3) :
    sub (U l) (U k)=add (smul (dot g (sub (corner t l) (corner t k))/2) g)
      (smul (strainRotation t U g) (J (sub (corner t l) (corner t k)))) := by
  let W := fun k : Fin 3 => sub (U k) (gradientModel g (corner t k))
  have hW : ∀ k l, dot (sub (corner t l) (corner t k)) (sub (W l) (W k))=0 := by
    intro k l
    have h1 := hs k l
    have h2 := gradientModel_strain g (corner t k) (corner t l) (H k) (H l) (hg k l)
    simp only [W,dot,sub] at h1 h2 ⊢
    grind
  have hk := killing_corner t W hnd hW k
  have hl := killing_corner t W hnd hW l
  have hm := gradientModel_sub g (corner t k) (corner t l)
  change W k=add (smul (strainRotation t U g) (J (corner t k)))
    (sub (W 0) (smul (strainRotation t U g) (J t.a))) at hk
  change W l=add (smul (strainRotation t U g) (J (corner t l)))
    (sub (W 0) (smul (strainRotation t U g) (J t.a))) at hl
  have hk1 := congrArg Prod.fst hk
  have hk2 := congrArg Prod.snd hk
  have hl1 := congrArg Prod.fst hl
  have hl2 := congrArg Prod.snd hl
  have hm1 := congrArg Prod.fst hm
  have hm2 := congrArg Prod.snd hm
  apply Prod.ext <;> simp only [W,sub,add,smul,J] at hk1 hk2 hl1 hl2 hm1 hm2 ⊢ <;> grind

/-- Exact decomposition on every tree face, from the inherited strain predicate. -/
theorem field_strain_difference (F : Nat) (Lay : Nat → Triangle Rat)
    (H : Nat → Fin 3 → Rat) (U : Nat → Fin 3 → Point Rat) (g : Nat → Point Rat)
    (hnd : ∀ i, i<F → Nondegenerate (Lay i)) (hs : FieldStrain F Lay H 0 U)
    (hg : ∀ i, i<F → ∀ k l, dot (g i) (sub (corner (Lay i) l) (corner (Lay i) k))=H i l-H i k)
    (i : Nat) (hi : i<F) (k l : Fin 3) :
    sub (U i l) (U i k)=add (smul (dot (g i) (sub (corner (Lay i) l) (corner (Lay i) k))/2) (g i))
      (smul (strainRotation (Lay i) (U i) (g i)) (J (sub (corner (Lay i) l) (corner (Lay i) k)))) := by
  apply face_strain_difference (Lay i) (U i) (H i) (g i) (hnd i hi) _ (hg i hi) k l
  intro k l
  simpa only [Rat.zero_mul,Rat.add_zero] using hs i hi k l

end ConvexUnfolding.SectionJ.Fib

#print axioms ConvexUnfolding.SectionJ.Fib.face_strain_difference
#print axioms ConvexUnfolding.SectionJ.Fib.field_strain_difference
