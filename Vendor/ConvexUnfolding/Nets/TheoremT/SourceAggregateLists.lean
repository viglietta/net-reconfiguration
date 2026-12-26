module

public import ConvexUnfolding.Nets.TheoremT.SourcePortHolonomy
public import ConvexUnfolding.Nets.TheoremT.SourceBudget

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Source component aggregates as inherited selected lists

The capped-disk sums use vertex lists. The mass and centered-moment estimates
use aligned Boolean, sample and curvature lists. These exact identities join
the two interfaces without evaluating any source construction.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped

open Lean.Grind ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.Fib.MC
open ConvexUnfolding.SectionC.SourceReferenceGradients

theorem filtered_mass (zs : List Nat) (pick : Nat → Bool) (k : Nat → Rat) :
    lsum (zs.filter pick) k=Fib.Loads.selSum (zs.map pick) (zs.map k) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.filter_cons,List.map_cons,Fib.Loads.selSum]
    cases hp : pick z <;> simp only [hp,Bool.false_eq_true,ite_false,ite_true,lsum_cons,ih] <;> grind

theorem filtered_moment (zs : List Nat) (pick : Nat → Bool)
    (samples : Nat → Sample) (k : Nat → Rat) (c : Rat) :
    lsum (zs.filter pick) (fun z => k z*((samples z).1-c))=
      Fib.Loads.selMoment c (zs.map pick) (zs.map samples) (zs.map k) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.filter_cons,List.map_cons,Fib.Loads.selMoment]
    cases hp : pick z <;> simp only [hp,Bool.false_eq_true,ite_false,ite_true,lsum_cons,ih] <;> grind

theorem centered_sum (zs : List Nat) (k y : Nat → Rat) (c : Rat) :
    lsum zs (fun z => k z*y z)-lsum zs k*c=lsum zs (fun z => k z*(y z-c)) := by
  rw [← lsum_mul,← lsum_sub]
  apply lsum_congr
  intro z _
  grind

def ownerMask (N : Nat) (o : List Nat) (c : Nat) : List Bool :=
  (sources N).map (fun z => decide (ownM o z=c))

theorem selected_mass_list (N : Nat) (o : List Nat) (c : Nat) (k : Nat → Rat) :
    mass (selected N o c) k=Fib.Loads.selSum (ownerMask N o c) ((sources N).map k) :=
  filtered_mass (sources N) (fun z => decide (ownM o z=c)) k

theorem total_mass_list (N : Nat) (k : Nat → Rat) :
    mass (sources N) k=Fib.Loads.selSum ((sources N).map (fun _ => true)) ((sources N).map k) := by
  have h := filtered_mass (sources N) (fun _ => true) k
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at h
  exact h

/-- All source abscissae equal the center's abscissa. The complete centered
moment therefore has zero horizontal coordinate and the inherited selected
ordinate moment as its vertical coordinate. -/
theorem selected_centered_moment (N : Nat) (o : List Nat) (c : Nat)
    (pos : Nat → Q2) (samples : Nat → Sample) (k : Nat → Rat) (O : Q2)
    (hx : ∀ z, src N z → (pos z).1=O.1)
    (hy : ∀ z, src N z → (samples z).1=(pos z).2) :
    sub2 (moment (selected N o c) pos k) (scale2 (mass (selected N o c) k) O)=
      (0,Fib.Loads.selMoment O.2 (ownerMask N o c) ((sources N).map samples) ((sources N).map k)) := by
  apply Prod.ext
  · change lsum (selected N o c) (fun z => k z*(pos z).1)-lsum (selected N o c) k*O.1=0
    rw [centered_sum]
    rw [lsum_congr _ _ (fun _ => 0) (by
      intro z hz
      rw [hx z ((selected_mem N o c z).mp hz).1]
      grind),lsum_zero]
  · change lsum (selected N o c) (fun z => k z*(pos z).2)-lsum (selected N o c) k*O.2=_
    rw [centered_sum]
    rw [lsum_congr _ _ (fun z => k z*((samples z).1-O.2)) (by
      intro z hz
      rw [hy z ((selected_mem N o c z).mp hz).1])]
    exact filtered_moment (sources N) (fun z => decide (ownM o z=c)) samples k O.2

theorem total_centered_moment (N : Nat) (pos : Nat → Q2) (samples : Nat → Sample)
    (k : Nat → Rat) (O : Q2)
    (hx : ∀ z, src N z → (pos z).1=O.1)
    (hy : ∀ z, src N z → (samples z).1=(pos z).2) :
    sub2 (moment (sources N) pos k) (scale2 (mass (sources N) k) O)=
      (0,Fib.Loads.selMoment O.2 ((sources N).map (fun _ => true))
        ((sources N).map samples) ((sources N).map k)) := by
  apply Prod.ext
  · change lsum (sources N) (fun z => k z*(pos z).1)-lsum (sources N) k*O.1=0
    rw [centered_sum]
    rw [lsum_congr _ _ (fun _ => 0) (by
      intro z hz
      rw [hx z ((sources_mem N z).mp hz)]
      grind),lsum_zero]
  · change lsum (sources N) (fun z => k z*(pos z).2)-lsum (sources N) k*O.2=_
    rw [centered_sum]
    rw [lsum_congr _ _ (fun z => k z*((samples z).1-O.2)) (by
      intro z hz
      rw [hy z ((sources_mem N z).mp hz)])]
    have h := filtered_moment (sources N) (fun _ => true) samples k O.2
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at h
    exact h

#print axioms selected_mass_list
#print axioms selected_centered_moment
#print axioms total_centered_moment
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped
