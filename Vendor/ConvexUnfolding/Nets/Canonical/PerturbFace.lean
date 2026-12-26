module

public import ConvexUnfolding.Nets.Canonical.PerturbStrain
public import ConvexUnfolding.Nets.Tables.CanonicalSlotMeaning

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A cap bound from three explicit footprint coordinates

The layout and its vertex map remain arbitrary throughout this proof.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Registered

theorem cap_gradient_coordinates (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (L : LayoutState)
    (q : Nat) (Q : Nat → Q2)
    (hQ : ∀ k : Fin 3, Q k.val=lP P N L (Labels.labelAt (lface L q) k)) :
    gradient Q (fun j => lH H N L (corner (lface L q) j)) (0,1,2)=capG P H N L q := by
  unfold capG
  apply gradient_congr_corners
  · intro k
    have hk : Labels.labelAt (0,1,2) k=k.val := by
      rcases ConvexUnfolding.SectionI.Fib.CP.fin3 k with rfl|rfl|rfl <;> rfl
    rw [hk]
    exact hQ k
  · intro k
    rcases ConvexUnfolding.SectionI.Fib.CP.fin3 k with rfl|rfl|rfl <;> rfl

theorem cap_lip_coordinates (P : Nat → Q2) (H K : Nat → Rat) (N : Nat) (L : LayoutState)
    (q : Nat) (Q : Nat → Q2) (B d : Rat)
    (hQ : ∀ k : Fin 3, Q k.val=lP P N L (Labels.labelAt (lface L q) k))
    (hh : ∀ k : Fin 3,
      let v := Labels.labelAt (lface L q) k
      (lH H N L v).abs≤5 ∧ (lH K N L v).abs≤5 ∧ (lH H N L v-lH K N L v).abs≤d)
    (hu : n1 (sub2 (Q 1) (Q 0))≤B) (hv : n1 (sub2 (Q 2) (Q 0))≤B)
    (hi : (det2 (sub2 (Q 1) (Q 0)) (sub2 (Q 2) (Q 0)))⁻¹.abs≤B)
    (p : Q2) (hp : n1 p≤B) :
    n1 (sub2 (capS P H N L q p) (capS P K N L q p))≤320*B^5*d := by
  change n1 (sub2 (strain (capG P H N L q) p) (strain (capG P K N L q) p))≤_
  rw [←cap_gradient_coordinates P H N L q Q hQ,←cap_gradient_coordinates P K N L q Q hQ]
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  exact strain_gradient_lip Q (fun j => lH H N L (corner (lface L q) j))
    (fun j => lH K N L (corner (lface L q) j)) (0,1,2) d B
    ⟨h0.1,h1.1,h2.1⟩ ⟨h0.2.1,h1.2.1,h2.2.1⟩ ⟨h0.2.2,h1.2.2,h2.2.2⟩ hu hv hi p hp

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.cap_lip_coordinates
