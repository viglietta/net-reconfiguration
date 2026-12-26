module

public import ConvexUnfolding.Nets.Canonical.FieldWitness
public import ConvexUnfolding.Nets.Unfoldings.GraphRigidity

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A single rigid placement on all faces of the W tree

The readiness witness of the original signed W run also proves reachability
by parent edges, permitting arbitrary orderings of the physical view records.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.AffineNormalization
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionJ.Development

noncomputable section

def wParentEdge (steps : List Step) (f g : Nat) : Prop :=
  ∃ s∈steps, sF s=f ∧ sG s=g ∧ g≠f

private theorem w_reach_aux (G : Nat → Nat → Prop) (root : Nat) (done : List Nat) (ss : List Step)
    (hr : readyRun done ss=true) (hd : ∀ i∈done, Reach G root i)
    (he : ∀ s∈ss, (sG s=sF s → sG s=root) ∧ (sG s≠sF s → G (sF s) (sG s))) :
    ∀ g∈ss.map sG, Reach G root g := by
  induction ss generalizing done with
  | nil => simp
  | cons s ss ih =>
    have hp := Bool.and_eq_true_iff.mp hr
    have h := hp.1
    simp only [readyStep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
    have edge := he s (List.mem_cons_self ..)
    have hg : Reach G root (sG s) := by
      by_cases e : sG s=sF s
      · rw [edge.1 e]
        exact .refl
      · exact .step (hd _ (h.1.1.resolve_left e)) (edge.2 e)
    intro g hm
    rcases List.mem_cons.mp hm with rfl|ht
    · exact hg
    · exact ih _ hp.2 (fun i hh => (List.mem_cons.mp hh).elim (fun h0 => h0 ▸ hg) (hd i))
        (fun t hm => he t (List.mem_cons_of_mem s hm)) g ht

theorem w_parent_reach (ss : List Step) (root : Nat) (hr : readyRun [] ss=true)
    (hroot : ∀ s∈ss, sG s=sF s → sG s=root) : ∀ g∈ss.map sG, Reach (wParentEdge ss) root g :=
  w_reach_aux _ root [] ss hr (by simp) (fun s hs => ⟨hroot s hs,fun h => ⟨s,hs,rfl,rfl,h⟩⟩)

/-- Corresponding actual hinge geometry determines every W record in the single root isometry. -/
theorem w_tree_placement (ss : List Step) (root n : Nat) (hr : readyRun [] ss=true)
    (hroot : ∀ s∈ss, sG s=sF s → sG s=root) (hn : root<n)
    (q r : Nat → Triangle Rat) (hnd : Nondegenerate (r root))
    (hm : ∀ i, i<n → ∀ k l : Fin 3, sq (sub (corner (q i) l) (corner (q i) k))=
      sq (sub (corner (r i) l) (corner (r i) k)))
    (he : ∀ s∈ss, sG s≠sF s → sG s<n ∧ ∃ a b c d : Fin 3, c≠d ∧
      corner (q (sF s)) a=corner (q (sG s)) c ∧ corner (q (sF s)) b=corner (q (sG s)) d ∧
      corner (r (sF s)) a=corner (r (sG s)) c ∧ corner (r (sF s)) b=corner (r (sG s)) d ∧
      Opposite (corner (q (sG s)) c) (corner (q (sG s)) d)
        (corner (q (sF s)) (remaining a b)) (corner (q (sG s)) (remaining c d)) ∧
      Opposite (corner (r (sG s)) c) (corner (r (sG s)) d)
        (corner (r (sF s)) (remaining a b)) (corner (r (sG s)) (remaining c d))) :
    ∀ g∈ss.map sG, q g=mapTriangle (normalize (r root) (q root)) (r g) := by
  intro g hg
  apply hinge_graph_normalize n (wParentEdge ss) q r root hn hnd hm _ g (w_parent_reach ss root hr hroot g hg)
  rintro i j ⟨s,hs,rfl,rfl,h⟩
  exact he s hs h

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_parent_reach
#print axioms ConvexUnfolding.SectionJ.Canonical.w_tree_placement
