module
public import ConvexUnfolding.Nets.Guards.AcycMesh

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A marked subset of retained hinges has a leaf

If every incident face of a marked hinge has another marked hinge, following
the hinges away from the traversal root gives a strictly increasing sequence
of visit indices. The finite traversal rules this out.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.MaskAdapter ConvexUnfolding.SectionI.H1Cert.Acyc

theorem no_retained_marked_boundary (m : Mesh) (mask : List Bool) (r : List Visit)
    (hr : RouteValid m mask r) (P : Nat → Prop)
    (hkeep : ∀ e, e < m.edges.length → P e → mask.getD e false = true)
    (hnext : ∀ e, e < m.edges.length → P e → ∀ f,
      (f = (edgeAt m e).face0 ∨ f = (edgeAt m e).face1) →
      ∃ t, t < m.edges.length ∧ P t ∧ t ≠ e ∧
        (f = (edgeAt m t).face0 ∨ f = (edgeAt m t).face1)) :
    ∀ e, e < m.edges.length → ¬ P e := by
  have sameVisit : ∀ i j, i < r.length → j < r.length →
      (visitAt r i).source = (visitAt r j).source → i = j := by
    intro i j hi hj h
    have he := congrArg (sourceToOrder r) h
    rwa [(rv_inv hr hi).2, (rv_inv hr hj).2] at he
  have descend : ∀ n j e, r.length - j = n → j < r.length →
      (visitAt r j).edge = e → e < m.edges.length → P e →
      ((visitAt r j).source = (edgeAt m e).face0 ∨
        (visitAt r j).source = (edgeAt m e).face1) → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j e hn hj hje he hP hf
      obtain ⟨t, ht, hPt, hte, hft⟩ := hnext e he hP _ hf
      obtain ⟨k, hk0, hk, hkt, hkfaces⟩ := retained_ends hr ht (hkeep t ht hPt)
      have hkj : k ≠ j := by
        intro h
        apply hte
        rw [← hkt, ← hje, h]
      have hpar : (visitAt r k).parent < k := (rv_link hr hk0 hk).1
      have hkpar : (visitAt r k).parent < r.length := Nat.lt_trans hpar hk
      have hcases : (visitAt r j).source = (visitAt r (visitAt r k).parent).source ∨
          (visitAt r j).source = (visitAt r k).source := by
        rcases hkfaces with ⟨a,b⟩ | ⟨a,b⟩
        · rwa [a,b] at hft
        · rw [a,b] at hft; exact hft.symm
      have hjk : j < k := by
        rcases hcases with h | h
        · have heq := sameVisit j _ hj hkpar h
          omega
        · exact (hkj (sameVisit j k hj hk h).symm).elim
      apply ih (r.length - k) (by omega) k t rfl hk hkt ht hPt
      rcases hkfaces with ⟨a,b⟩ | ⟨a,b⟩
      · exact Or.inr b.symm
      · exact Or.inl b.symm
  intro e he hP
  obtain ⟨j, _, hj, hje, hfaces⟩ := retained_ends hr he (hkeep e he hP)
  apply descend (r.length - j) j e rfl hj hje he hP
  rcases hfaces with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inr b.symm
  · exact Or.inl b.symm

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.no_retained_marked_boundary
