module

public import ConvexUnfolding.Nets.TheoremT.ActualSourceRows

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Algebraic end of the actual source port-holonomy argument

Total curvature and its two moments uniquely determine the three root corner
losses. The two port differences then give exactly `Ext.sourcePhases`, after
one common gauge subtraction. Boundary cancellation and the actual geometric
bindings are separate inputs, not asserted by a new data structure.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext

theorem sub2_same (p : Q2) : sub2 p p=(0,0) := by
  simp only [sub2,Rat.sub_self]

theorem det2_zero_first (p : Q2) : det2 (0,0) p=0 := by unfold det2; grind
theorem det2_zero_second (p : Q2) : det2 p (0,0)=0 := by unfold det2; grind

theorem bary_roots (P : Nat → Q2) (hd : det2 (sub2 (P 1) (P 0)) (sub2 (P 2) (P 0))≠0) :
    bary P (P 0)=(1,0,0) ∧ bary P (P 1)=(0,1,0) ∧ bary P (P 2)=(0,0,1) := by
  have h1 : det2 (sub2 (P 2) (P 1)) (sub2 (P 0) (P 1))=
      det2 (sub2 (P 1) (P 0)) (sub2 (P 2) (P 0)) := by unfold det2 sub2; grind
  have h2 : det2 (sub2 (P 0) (P 2)) (sub2 (P 1) (P 2))=
      det2 (sub2 (P 1) (P 0)) (sub2 (P 2) (P 0)) := by unfold det2 sub2; grind
  have hdiv : det2 (sub2 (P 1) (P 0)) (sub2 (P 2) (P 0))/
      det2 (sub2 (P 1) (P 0)) (sub2 (P 2) (P 0))=1 := by grind
  have hz : ∀ d : Rat, 0/d=0 := by intro d; simp only [Rat.div_def,Rat.zero_mul]
  refine ⟨?_,?_,?_⟩
  · unfold bary
    dsimp only
    rw [sub2_same,det2_zero_first,det2_zero_second,hdiv,hz]
  · unfold bary
    dsimp only
    rw [sub2_same,det2_zero_first,det2_zero_second,h1,hdiv,hz]
  · unfold bary
    dsimp only
    rw [sub2_same,det2_zero_first,det2_zero_second,h2,hdiv,hz]

theorem ell_add (P : Nat → Q2) (s t : Rat) (m n : Q2) (i : Nat) :
    ell P (s+t) (add2 m n) i=ell P s m i+ell P t n i := by
  unfold ell add2
  grind

def rootMoment (P : Nat → Q2) (a0 a1 a2 : Rat) : Q2 :=
  add2 (add2 (scale2 a0 (P 0)) (scale2 a1 (P 1))) (scale2 a2 (P 2))

/-- The affine moment formula is the unique reconstruction from the three
noncollinear root positions. -/
theorem ell_root_moment (P : Nat → Q2) (hd : det2 (sub2 (P 1) (P 0)) (sub2 (P 2) (P 0))≠0)
    (a0 a1 a2 : Rat) (i : Nat) (hi : i<3) :
    ell P (a0+a1+a2) (rootMoment P a0 a1 a2) i=tri3 (a0,a1,a2) i := by
  obtain ⟨h0,h1,h2⟩ := bary_roots P hd
  unfold rootMoment
  rw [ell_add,ell_add,ell_at_center,ell_at_center,ell_at_center,h0,h1,h2]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> simp only [tri3] <;> grind

theorem moment_from_scores (P : Nat → Q2) (a0 a1 a2 s : Rat) (m : Q2)
    (h : ∀ e p : Q2,
      a0*dot2 e (sub2 p (P 0))+a1*dot2 e (sub2 p (P 1))+a2*dot2 e (sub2 p (P 2))=
        s*dot2 e p-dot2 e m) :
    a0+a1+a2=s ∧ rootMoment P a0 a1 a2=m := by
  have hx0 := h (1,0) (0,0)
  have hx1 := h (1,0) (1,0)
  have hy0 := h (0,1) (0,0)
  unfold dot2 sub2 at hx0 hx1 hy0
  constructor
  · grind
  · apply Prod.ext <;> simp only [rootMoment,add2,scale2] <;> grind

/-- The corner deficits obtained by comparing the actual and ideal disk are
the same `ell` coefficients evaluated by the existing source phase code. -/
theorem deficits_from_scores (P : Nat → Q2)
    (hd : det2 (sub2 (P 1) (P 0)) (sub2 (P 2) (P 0))≠0)
    (a0 a1 a2 s : Rat) (m : Q2)
    (h : ∀ e p : Q2,
      a0*dot2 e (sub2 p (P 0))+a1*dot2 e (sub2 p (P 1))+a2*dot2 e (sub2 p (P 2))=
        s*dot2 e p-dot2 e m) (i : Nat) (hi : i<3) :
    ell P s m i=tri3 (a0,a1,a2) i := by
  obtain ⟨hs,hm⟩ := moment_from_scores P a0 a1 a2 s m h
  rw [← hs,← hm]
  exact ell_root_moment P hd a0 a1 a2 i hi

/-- Two port-holonomy differences, plus the total disk curvature moments,
identify all three phases after subtracting the third port's common gauge. -/
theorem phases_from_holonomy (P : Nat → Q2)
    (hd : det2 (sub2 (P 1) (P 0)) (sub2 (P 2) (P 0))≠0)
    (G : Nat → Q2 → Q2) (a0 a1 a2 s0 s : Rat) (m0 m : Q2)
    (hloss : ∀ e p : Q2,
      a0*dot2 e (sub2 p (P 0))+a1*dot2 e (sub2 p (P 1))+a2*dot2 e (sub2 p (P 2))=
        s*dot2 e p-dot2 e m)
    (h20 : ∀ p, sub2 (G 2 p) (G 0 p)=
      J2 (sub2 (scale2 a0 (sub2 p (P 0))) (sub2 (scale2 s0 p) m0)))
    (h12 : ∀ p, sub2 (G 1 p) (G 2 p)=scale2 a2 (J2 (sub2 p (P 2)))) :
    ∀ i, i<3 → ∀ p, sub2 (G i p) (G 2 p)=
      phaseAt ((sourcePhases P s0 s m0.1 m0.2 m.1 m.2).getD i (0,(0,0))) p := by
  have h0 : ell P s m 0=a0 := deficits_from_scores P hd a0 a1 a2 s m hloss 0 (by decide)
  have h2 : ell P s m 2=a2 := deficits_from_scores P hd a0 a1 a2 s m hloss 2 (by decide)
  intro i hi p
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rw [phase_zero,h0]
    have h := h20 p
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> simp only [sub2,scale2,J2] at hx hy ⊢ <;> grind
  · rw [phase_one,h2]
    exact h12 p
  · rw [phase_two,sub2_same]

#print axioms ell_root_moment
#print axioms deficits_from_scores
#print axioms phases_from_holonomy
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
