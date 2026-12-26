module

public import ConvexUnfolding.Nets.Unfoldings.FieldPullback
public import ConvexUnfolding.Nets.Guards.HubWitness
public import ConvexUnfolding.Nets.Tables.H1HubCrossing

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Theorem T rows in the common inverse rigid frame
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionI.H1Cert.Hub

theorem carry_pullVector (s t q : Triangle Rat) (w : Rat × Rat × Rat) :
    carry (mapTriangle (pullVector s t) q) w=pullVector s t (carry q w) := by
  unfold carry combination mapTriangle pullVector dot
  apply Prod.ext <;> simp only <;> grind

theorem carry_inversePoint (s t q : Triangle Rat) (w : Rat × Rat × Rat) (hw : Bary w) :
    carry (mapTriangle (inversePoint s t) q) w=inversePoint s t (carry q w) := by
  unfold carry combination mapTriangle inversePoint pullVector sub add dot
  unfold Bary at hw
  apply Prod.ext <;> simp only <;> grind

theorem Dval_pullback (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (q : Nat → Triangle Rat) (f g : Nat) (a b c : Rat × Rat × Rat)
    (ha : Bary a) (hb : Bary b) (hc : Bary c) :
    Dval (inverseLayout s t q) f g a b c=
      (orient t.a t.b t.c/orient s.a s.b s.c)*Dval q f g a b c := by
  simp only [Dval,inverseLayout,carry_inversePoint s t _ a ha,carry_inversePoint s t _ b hb,
    carry_inversePoint s t _ c hc,inversePoint_difference,pullVector_det s t hd hg]

theorem D1val_pullback (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (q : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (f g : Nat) (a b c : Rat × Rat × Rat) (ha : Bary a) (hb : Bary b) (hc : Bary c) :
    D1val (inverseLayout s t q) (pulledField s t U) f g a b c=
      (orient t.a t.b t.c/orient s.a s.b s.c)*D1val q U f g a b c := by
  have hh : ∀ i, cornerTri (pulledField s t U) i=mapTriangle (pullVector s t) (cornerTri U i) := fun _ => rfl
  simp only [D1val,inverseLayout,hh,carry_pullVector,carry_inversePoint s t _ a ha,
    carry_inversePoint s t _ b hb,carry_inversePoint s t _ c hc,inversePoint_difference,
    ← pullVector_sub,pullVector_det s t hd hg]
  grind

theorem normalize_sign (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t) :
    orient t.a t.b t.c/orient s.a s.b s.c=1 ∨
      orient t.a t.b t.c/orient s.a s.b s.c= -1 := by
  have hh := determinant_ratio_square (sub s.b s.a) (sub s.c s.a) (sub t.b t.a) (sub t.c t.a) hd hg
  exact square_two_signs _ 1 (by simpa only [orient_as_det,Rat.mul_one] using hh)

theorem Dval_swap_weights (q : Nat → Triangle Rat) (f g : Nat) (a b c : Rat × Rat × Rat) :
    Dval q f g b a c= -Dval q f g a b c := by
  unfold Dval det sub
  grind

theorem D1val_swap_weights (q : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (f g : Nat) (a b c : Rat × Rat × Rat) : D1val q U f g b a c= -D1val q U f g a b c := by
  unfold D1val det sub
  grind

theorem theoremT_pullback (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (F : Nat) (X q : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (hAdm : ∀ w, Adm w → Bary w) (scale step Γ : Rat)
    (hT : ThmTF F X q U Adm scale step Γ) :
    ThmTF F (inverseLayout s t X) (inverseLayout s t q) (pulledField s t U) Adm scale step Γ := by
  intro f g a b c hf hg' ha hb hc
  have hh := hT f g a b c hf hg' ha hb hc
  rw [Dval_pullback s t hd hg X f g a b c (hAdm a ha) (hAdm b hb) (hAdm c hc),
    Dval_pullback s t hd hg q f g a b c (hAdm a ha) (hAdm b hb) (hAdm c hc),
    D1val_pullback s t hd hg q U f g a b c (hAdm a ha) (hAdm b hb) (hAdm c hc)]
  rcases normalize_sign s t hd hg with he|he
  · simpa only [he,Rat.one_mul] using hh
  · have hneg : -1*Dval X f g a b c-scale*(-1*Dval q f g a b c)-step*(-1*D1val q U f g a b c)=
        -(Dval X f g a b c-scale*Dval q f g a b c-step*D1val q U f g a b c) := by grind
    rw [he,hneg,Rat.abs_neg]
    exact hh

theorem corT_pullback (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (F : Nat) (X q : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (hAdm : ∀ w, Adm w → Bary w) (C Γ : Rat)
    (hT : CorTF F X q U Adm C Γ) :
    CorTF F (inverseLayout s t X) (inverseLayout s t q) (pulledField s t U) Adm C Γ := by
  have h0 := fun q f g a b c ha hb hc =>
    Dval_pullback s t hd hg q f g a b c (hAdm a ha) (hAdm b hb) (hAdm c hc)
  have h1 := fun f g a b c ha hb hc =>
    D1val_pullback s t hd hg q U f g a b c (hAdm a ha) (hAdm b hb) (hAdm c hc)
  rcases normalize_sign s t hd hg with he|he
  · constructor
    · intro f g a b c hf hg' ha hb hc hrow
      rw [h0 q f g a b c ha hb hc,he,Rat.one_mul] at hrow
      rw [h0 X f g a b c ha hb hc,he,Rat.one_mul]
      exact hT.1 f g a b c hf hg' ha hb hc hrow
    · intro f g a b c hf hg' ha hb hc hz hrow
      rw [h0 q f g a b c ha hb hc,he,Rat.one_mul] at hz
      rw [h1 f g a b c ha hb hc,he,Rat.one_mul] at hrow
      rw [h0 X f g a b c ha hb hc,he,Rat.one_mul]
      exact hT.2 f g a b c hf hg' ha hb hc hz hrow
  · have h0' : ∀ q f g a b c, Adm a → Adm b → Adm c →
        Dval (inverseLayout s t q) f g a b c=Dval q f g b a c := by
      intro q f g a b c ha hb hc
      rw [h0 q f g a b c ha hb hc,he,Dval_swap_weights]
      grind
    have h1' : ∀ f g a b c, Adm a → Adm b → Adm c →
        D1val (inverseLayout s t q) (pulledField s t U) f g a b c=D1val q U f g b a c := by
      intro f g a b c ha hb hc
      rw [h1 f g a b c ha hb hc,he,D1val_swap_weights]
      grind
    constructor
    · intro f g a b c hf hg' ha hb hc hrow
      rw [h0' q f g a b c ha hb hc] at hrow
      rw [h0' X f g a b c ha hb hc]
      exact hT.1 f g b a c hf hg' hb ha hc hrow
    · intro f g a b c hf hg' ha hb hc hz hrow
      rw [h0' q f g a b c ha hb hc] at hz
      rw [h1' f g a b c ha hb hc] at hrow
      rw [h0' X f g a b c ha hb hc]
      exact hT.2 f g b a c hf hg' hb ha hc hz hrow

#print axioms theoremT_pullback
#print axioms corT_pullback
end ConvexUnfolding.SectionJ.Development
