module

public import ConvexUnfolding.Nets.Heights.Congruence
public import ConvexUnfolding.Nets.Fibers.SourceLoads
public import ConvexUnfolding.Nets.Canonical.PerturbAlgebra

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Quantitative source-phase comparison

The actual source sums and moments need not equal their nominal values. This
module proves the affine identities and interval bounds for the existing
`Ext.sourcePhases` at arbitrary actual aggregates. It does not identify these
phases with the field of a full source tree; that is the separate geometric
port-phase assertion of AMB Lemma 6.9.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
  ConvexUnfolding.SectionC.CircuitBounds

namespace SourcePhase

/-- Coordinatewise symmetric interval, in the unscaled table plane. -/
def Box (p : Q2) (M : Rat) : Prop := Bounded p.1 M ∧ Bounded p.2 M

theorem box_zero (M : Rat) (hM : 0≤M) : Box (0,0) M :=
  ⟨bounded_zero M hM,bounded_zero M hM⟩

theorem box_mono (p : Q2) (M N : Rat) (hp : Box p M) (h : M≤N) : Box p N :=
  ⟨bounded_mono _ _ _ hp.1 h,bounded_mono _ _ _ hp.2 h⟩

theorem box_add (p q : Q2) (M N : Rat) (hp : Box p M) (hq : Box q N) :
    Box (add2 p q) (M+N) :=
  ⟨bounded_add _ _ _ _ hp.1 hq.1,bounded_add _ _ _ _ hp.2 hq.2⟩

theorem box_sub (p q : Q2) (M N : Rat) (hp : Box p M) (hq : Box q N) :
    Box (sub2 p q) (M+N) :=
  ⟨bounded_sub _ _ _ _ hp.1 hq.1,bounded_sub _ _ _ _ hp.2 hq.2⟩

theorem box_scale (a : Rat) (p : Q2) (M N : Rat) (ha : Bounded a M) (hp : Box p N) :
    Box (scale2 a p) (M*N) :=
  ⟨bounded_mul _ _ _ _ ha hp.1,bounded_mul _ _ _ _ ha hp.2⟩

theorem box_J (p : Q2) (M : Rat) (hp : Box p M) : Box (J2 p) M :=
  ⟨bounded_neg _ _ hp.2,hp.1⟩

theorem det_box (p q : Q2) (M N : Rat) (hp : Box p M) (hq : Box q N) :
    Bounded (det2 p q) (2*M*N) := by
  have h := bounded_sub _ _ _ _ (bounded_mul _ _ _ _ hp.1 hq.2)
    (bounded_mul _ _ _ _ hp.2 hq.1)
  have he : M*N+M*N=2*M*N := by grind
  rw [he] at h
  exact h

/-- The affine barycentric moment used literally by `sourcePhases`. -/
def ell (P : Nat → Q2) (s : Rat) (m : Q2) (i : Nat) : Rat :=
  tri3 (bary P (0,0)) i*s+
    (tri3 (bary P (1,0)) i-tri3 (bary P (0,0)) i)*m.1+
    (tri3 (bary P (0,1)) i-tri3 (bary P (0,0)) i)*m.2

/-- Evaluation of a rotation/translation pair as a planar Killing field. -/
def phaseAt (phi : Rat × Q2) (p : Q2) : Q2 := add2 phi.2 (scale2 phi.1 (J2 p))

theorem bary_affine (P : Nat → Q2) (p : Q2) (i : Nat) :
    tri3 (bary P p) i=tri3 (bary P (0,0)) i+
      (tri3 (bary P (1,0)) i-tri3 (bary P (0,0)) i)*p.1+
      (tri3 (bary P (0,1)) i-tri3 (bary P (0,0)) i)*p.2 := by
  unfold tri3
  split <;> (try split) <;>
    (unfold bary det2 sub2; simp only [Rat.div_def]; grind)

theorem ell_at_center (P : Nat → Q2) (s : Rat) (O : Q2) (i : Nat) :
    ell P s (scale2 s O) i=s*tri3 (bary P O) i := by
  rw [bary_affine]
  unfold ell scale2
  grind

/-- The exact error separates total mass error from the centered first moment. -/
theorem ell_difference (P : Nat → Q2) (s t : Rat) (m O : Q2) (i : Nat) :
    ell P s m i-t*tri3 (bary P O) i=
      tri3 (bary P O) i*(s-t)+
        (tri3 (bary P (1,0)) i-tri3 (bary P (0,0)) i)*(m.1-s*O.1)+
        (tri3 (bary P (0,1)) i-tri3 (bary P (0,0)) i)*(m.2-s*O.2) := by
  rw [bary_affine P O i]
  unfold ell
  grind

theorem ell_difference_bound (P : Nat → Q2) (s t E M : Rat) (m O : Q2) (i : Nat)
    (hlam : Bounded (tri3 (bary P O) i) 1)
    (hx : Bounded (tri3 (bary P (1,0)) i-tri3 (bary P (0,0)) i) 2)
    (hy : Bounded (tri3 (bary P (0,1)) i-tri3 (bary P (0,0)) i) 2)
    (hs : Bounded (s-t) E) (hm : Box (sub2 m (scale2 s O)) M) :
    Bounded (ell P s m i-t*tri3 (bary P O) i) (E+4*M) := by
  rw [ell_difference]
  have h1 := bounded_mul _ _ _ _ hlam hs
  have h2 := bounded_mul _ _ _ _ hx hm.1
  have h3 := bounded_mul _ _ _ _ hy hm.2
  have h := bounded_add _ _ _ _ (bounded_add _ _ _ _ h1 h2) h3
  have he : (1:Rat)*E+2*M+2*M=E+4*M := by grind
  rw [he] at h
  exact h

theorem phase_zero (P : Nat → Q2) (s0 s : Rat) (m0 m p : Q2) :
    phaseAt ((sourcePhases P s0 s m0.1 m0.2 m.1 m.2).getD 0 (0,(0,0))) p=
      J2 (sub2 (sub2 (scale2 s0 p) m0) (scale2 (ell P s m 0) (sub2 p (P 0)))) := by
  change add2 (scale2 (-1) (J2 (sub2 m0 (scale2 (ell P s m 0) (P 0)))))
    (scale2 (s0-ell P s m 0) (J2 p))=_
  apply Prod.ext <;> simp only [add2,scale2,J2,sub2] <;> grind

theorem phase_one (P : Nat → Q2) (s0 s : Rat) (m0 m p : Q2) :
    phaseAt ((sourcePhases P s0 s m0.1 m0.2 m.1 m.2).getD 1 (0,(0,0))) p=
      scale2 (ell P s m 2) (J2 (sub2 p (P 2))) := by
  change add2 (scale2 (-(ell P s m 2)) (J2 (P 2)))
    (scale2 (ell P s m 2) (J2 p))=_
  apply Prod.ext <;> simp only [add2,scale2,J2,sub2] <;> grind

theorem phase_two (P : Nat → Q2) (s0 s : Rat) (m0 m p : Q2) :
    phaseAt ((sourcePhases P s0 s m0.1 m0.2 m.1 m.2).getD 2 (0,(0,0))) p=(0,0) := by
  change add2 (0,0) (scale2 0 (J2 p))=(0,0)
  simp only [add2,scale2,Rat.zero_mul,Rat.zero_add]

theorem phase_zero_difference (P : Nat → Q2) (s0 s nu : Rat) (m0 m O p : Q2) :
    sub2 (phaseAt ((sourcePhases P s0 s m0.1 m0.2 m.1 m.2).getD 0 (0,(0,0))) p)
      (phaseAt ((sourcePhases P nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)).getD 0 (0,(0,0))) p)=
    J2 (sub2 (sub2 (scale2 (s0-nu) (sub2 p O)) (sub2 m0 (scale2 s0 O)))
      (scale2 (ell P s m 0-3*nu*tri3 (bary P O) 0) (sub2 p (P 0)))) := by
  rw [phase_zero,phase_zero P nu (3*nu) (nu*O.1,nu*O.2) (3*nu*O.1,3*nu*O.2) p]
  change sub2 (J2 (sub2 (sub2 (scale2 s0 p) m0) (scale2 (ell P s m 0) (sub2 p (P 0)))))
    (J2 (sub2 (sub2 (scale2 nu p) (scale2 nu O))
      (scale2 (ell P (3*nu) (scale2 (3*nu) O) 0) (sub2 p (P 0)))))=_
  rw [ell_at_center]
  apply Prod.ext <;> simp only [sub2,scale2,J2] <;> grind

theorem phase_one_difference (P : Nat → Q2) (s0 s nu : Rat) (m0 m O p : Q2) :
    sub2 (phaseAt ((sourcePhases P s0 s m0.1 m0.2 m.1 m.2).getD 1 (0,(0,0))) p)
      (phaseAt ((sourcePhases P nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)).getD 1 (0,(0,0))) p)=
    scale2 (ell P s m 2-3*nu*tri3 (bary P O) 2) (J2 (sub2 p (P 2))) := by
  rw [phase_one,phase_one P nu (3*nu) (nu*O.1,nu*O.2) (3*nu*O.1,3*nu*O.2) p]
  change sub2 (scale2 (ell P s m 2) (J2 (sub2 p (P 2))))
    (scale2 (ell P (3*nu) (scale2 (3*nu) O) 2) (J2 (sub2 p (P 2))))=_
  rw [ell_at_center]
  apply Prod.ext <;> simp only [sub2,scale2] <;> grind

/-- At the stronger proved mass tolerance, every selected source phase changes
by at most `19E` on the box of radius four. All numerical hypotheses concern
the three root points, the circumcenter, and the mass/moment errors. -/
theorem phase_difference_bound (P : Nat → Q2) (s0 s nu E : Rat) (m0 m O p : Q2)
    (hE : 0≤E) (hs0 : Bounded (s0-nu) E) (hs : Bounded (s-3*nu) E)
    (hm0 : Box (sub2 m0 (scale2 s0 O)) (E/4)) (hm : Box (sub2 m (scale2 s O)) (E/4))
    (hlam : ∀ i, i=0 ∨ i=2 → Bounded (tri3 (bary P O) i) 1)
    (hx : ∀ i, i=0 ∨ i=2 → Bounded (tri3 (bary P (1,0)) i-tri3 (bary P (0,0)) i) 2)
    (hy : ∀ i, i=0 ∨ i=2 → Bounded (tri3 (bary P (0,1)) i-tri3 (bary P (0,0)) i) 2)
    (hO : Box O 2) (hP : Box p 4) (h0 : Box (P 0) 2) (h2 : Box (P 2) 2)
    (i : Nat) (hi : i<3) :
    Box (sub2 (phaseAt ((sourcePhases P s0 s m0.1 m0.2 m.1 m.2).getD i (0,(0,0))) p)
      (phaseAt ((sourcePhases P nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)).getD i (0,(0,0))) p)) (19*E) := by
  have hell : ∀ j, j=0 ∨ j=2 → Bounded (ell P s m j-3*nu*tri3 (bary P O) j) (2*E) := by
    intro j hj
    have h := ell_difference_bound P s (3*nu) E (E/4) m O j (hlam j hj) (hx j hj) (hy j hj) hs hm
    have he : E+4*(E/4)=2*E := by grind
    rw [he] at h
    exact h
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rw [phase_zero_difference]
    have ha := box_scale _ _ _ _ hs0 (box_sub p O 4 2 hP hO)
    have hb := box_scale _ _ _ _ (hell 0 (Or.inl rfl)) (box_sub p (P 0) 4 2 hP h0)
    have hc := box_J _ _ (box_sub _ _ _ _ (box_sub _ _ _ _ ha hm0) hb)
    exact box_mono _ _ _ hc (by grind)
  · rw [phase_one_difference]
    have h := box_scale _ _ _ _ (hell 2 (Or.inr rfl)) (box_J _ _ (box_sub p (P 2) 4 2 hP h2))
    exact box_mono _ _ _ h (by grind)
  · rw [phase_two,phase_two P nu (3*nu) (nu*O.1,nu*O.2) (3*nu*O.1,3*nu*O.2) p]
    simp only [sub2,Rat.sub_self]
    exact box_zero _ (by grind)

end SourcePhase

#print axioms SourcePhase.bary_affine
#print axioms SourcePhase.ell_difference_bound
#print axioms SourcePhase.phase_difference_bound
end ConvexUnfolding.SectionJ.TheoremT
