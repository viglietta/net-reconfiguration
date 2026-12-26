module

public import ConvexUnfolding.Nets.Unfoldings.RowPullback
public import ConvexUnfolding.Nets.TheoremT.SourcePortHolonomy

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Subtracting one common infinitesimal rigid motion
The field strain, hinge gluing, and every barycentric first-order row remain
unchanged. The source's third port is such a motion with explicit coefficients.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionI.H1Cert.Hub ConvexUnfolding.SectionI.PropW

def subtractMotion (q : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (ω : Rat) (b : Point Rat) : Nat → Fin 3 → Point Rat :=
  fun i k => sub (U i k) (add (smul ω (J (corner (q i) k))) b)

theorem subtractMotion_glue_at (q : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (ω : Rat) (b : Point Rat) (i j : Nat) (k l : Fin 3)
    (hP : corner (q i) k=corner (q j) l) (hU : U i k=U j l) :
    subtractMotion q U ω b i k=subtractMotion q U ω b j l := by
  simp only [subtractMotion,hP,hU]

theorem subtractMotion_glued (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (ω : Rat) (b : Point Rat)
    (ht : TreeGlued F parent left right q) (hu : FieldGlued F parent left right U) :
    FieldGlued F parent left right (subtractMotion q U ω b) := by
  intro i h0 hi
  exact ⟨subtractMotion_glue_at q U ω b i (parent i) 0 (left i) (ht i h0 hi).2.1 (hu i h0 hi).1,
    subtractMotion_glue_at q U ω b i (parent i) 1 (right i) (ht i h0 hi).2.2 (hu i h0 hi).2⟩

theorem subtractMotion_strain (F : Nat) (q : Nat → Triangle Rat) (H : Nat → Fin 3 → Rat)
    (κ : Rat) (U : Nat → Fin 3 → Point Rat) (ω : Rat) (b : Point Rat)
    (hu : FieldStrain F q H κ U) : FieldStrain F q H κ (subtractMotion q U ω b) := by
  intro i hi k l
  have hh := hu i hi k l
  have he : dot (sub (corner (q i) l) (corner (q i) k))
      (sub (subtractMotion q U ω b i l) (subtractMotion q U ω b i k))=
      dot (sub (corner (q i) l) (corner (q i) k)) (sub (U i l) (U i k)) := by
    unfold subtractMotion dot sub add smul J
    grind
  rw [he]
  exact hh

theorem subtractMotion_firstOrder (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q : Nat → Triangle Rat) (H : Nat → Fin 3 → Rat) (U : Nat → Fin 3 → Point Rat)
    (ω : Rat) (b : Point Rat) (ht : TreeGlued F parent left right q)
    (hu : FirstOrderField F parent left right q H U) :
    FirstOrderField F parent left right q H (subtractMotion q U ω b) :=
  ⟨subtractMotion_glued F parent left right q U ω b ht hu.1,
    subtractMotion_strain F q H 0 U ω b hu.2⟩

theorem D1_subtractMotion (q : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (ω : Rat) (b : Point Rat) (f g : Nat) (wa wb wc : Rat × Rat × Rat)
    (ha : Bary wa) (hb : Bary wb) (hc : Bary wc) :
    D1val q (subtractMotion q U ω b) f g wa wb wc=D1val q U f g wa wb wc := by
  let M := fun i k => add (smul ω (J (corner (q i) k))) b
  have h := D1_sub q U M f g wa wb wc
  rw [D1_motion q M ω b f g wa wb wc ha hb hc (fun _ _ _ => rfl),Rat.zero_add] at h
  exact h.symm

theorem theoremT_subtractMotion (F : Nat) (X q : Nat → Triangle Rat)
    (U : Nat → Fin 3 → Point Rat) (ω : Rat) (b : Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (hAdm : ∀ w, Adm w → Bary w) (scale step Γ : Rat)
    (ht : ThmTF F X q U Adm scale step Γ) :
    ThmTF F X q (subtractMotion q U ω b) Adm scale step Γ := by
  intro f g a c d hf hg ha hc hd
  rw [D1_subtractMotion q U ω b f g a c d (hAdm a ha) (hAdm c hc) (hAdm d hd)]
  exact ht f g a c d hf hg ha hc hd

theorem corT_subtractMotion (F : Nat) (X q : Nat → Triangle Rat)
    (U : Nat → Fin 3 → Point Rat) (ω : Rat) (b : Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (hAdm : ∀ w, Adm w → Bary w) (C Γ : Rat)
    (ht : CorTF F X q U Adm C Γ) :
    CorTF F X q (subtractMotion q U ω b) Adm C Γ := by
  refine ⟨ht.1,?_⟩
  intro f g a c d hf hg ha hc hd hz hh
  rw [D1_subtractMotion q U ω b f g a c d (hAdm a ha) (hAdm c hc) (hAdm d hd)] at hh
  exact ht.2 f g a c d hf hg ha hc hd hz hh

open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped
  ConvexUnfolding.SectionI.Fib.Hol

theorem edgeRigid_motion (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (F z w : Nat) (p : Point Rat) :
    edgeRigid pos u F z w p=add (smul (rotOf pos u F z w) (J p))
      (sub (u F z) (smul (rotOf pos u F z w) (J (pos z)))) := by
  unfold edgeRigid add sub smul J
  apply Prod.ext <;> simp only <;> grind

theorem source_port_two_motion (N : Nat) (pos : Nat → Point Rat)
    (u : Nat → Nat → Point Rat) (p : Point Rat) :
    port N pos u 2 p=add (smul (rotOf pos u 0 0 2) (J p))
      (sub (u 0 0) (smul (rotOf pos u 0 0 2) (J (pos 0)))) := by
  simpa only [port,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,ite_false]
    using edgeRigid_motion pos u 0 0 2 p

#print axioms D1_subtractMotion
#print axioms subtractMotion_firstOrder
#print axioms theoremT_subtractMotion
#print axioms corT_subtractMotion
#print axioms source_port_two_motion
end ConvexUnfolding.SectionJ.Development
