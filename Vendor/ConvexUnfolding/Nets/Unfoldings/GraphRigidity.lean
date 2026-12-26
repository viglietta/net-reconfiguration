module

public import ConvexUnfolding.Nets.TheoremT.Overlap
public import ConvexUnfolding.Nets.TheoremT.FirstOrder

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Rigid placement on connected sets of retained hinges

All statements are geometric identities
over rational coordinates. Connectivity may come from any retained subgraph;
it need not be the parent order of the complete checker traversal.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.AffineNormalization ConvexUnfolding.ConnectedDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.RationalTriangleTransfer
  ConvexUnfolding.MaskPermutation

/-- The opposite-side condition removes the two possible metric placements. -/
theorem opposite_hinge_unique (a b p c d : Point Rat)
    (hc : Opposite a b p c) (hd : Opposite a b p d)
    (hs : sq (sub c a)=sq (sub d a))
    (ht : sq (sub c b)=sq (sub d b)) : c=d := by
  have hp : orient a b p≠0 := by unfold Opposite at hc; grind
  have hu := hinge_length_nonzero a b p hp
  have hec : sub (sub b a) (sub c a)=sub b c := by
    apply Prod.ext <;> unfold sub <;> grind
  have hed : sub (sub b a) (sub d a)=sub b d := by
    apply Prod.ext <;> unfold sub <;> grind
  have hst : sq (sub (sub b a) (sub c a))=sq (sub (sub b a) (sub d a)) := by
    rw [hec,hed,squared_distance_symm b c,squared_distance_symm b d]
    exact ht
  have hm := sameGram_of_three_sides (sub b a) (sub d a) (sub b a) (sub c a)
    rfl hs hst
  have hside : (0<det (sub b a) (sub c a) ∧ 0<det (sub b a) (sub d a)) ∨
      (det (sub b a) (sub c a)<0 ∧ det (sub b a) (sub d a)<0) := by
    change (0<orient a b c ∧ 0<orient a b d) ∨ (orient a b c<0 ∧ orient a b d<0)
    unfold Opposite at hc hd
    grind
  have he := same_side_metric_unique (sub b a) (sub c a) (sub d a) hu hm.2.1 hs hside
  apply Prod.ext <;> unfold sub at he <;> grind

theorem triangle_eq_of_hinge_corners (q r : Triangle Rat) (i j : Fin 3) (hij : i≠j)
    (hi : corner q i=corner r i) (hj : corner q j=corner r j)
    (hk : corner q (remaining i j)=corner r (remaining i j)) : q=r := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl
  all_goals first | exact False.elim (hij rfl) | skip
  all_goals cases q; cases r; simp_all [corner,remaining]

/-- A triangle is fixed by its retained edge, metric, and opposite hinge side. -/
theorem placed_triangle_unique (q r : Triangle Rat) (i j : Fin 3) (hij : i≠j)
    (hi : corner q i=corner r i) (hj : corner q j=corner r j)
    (hm : ∀ k l : Fin 3, sq (sub (corner q l) (corner q k))=
      sq (sub (corner r l) (corner r k)))
    (p : Point Rat)
    (hq : Opposite (corner q i) (corner q j) p (corner q (remaining i j)))
    (hr : Opposite (corner r i) (corner r j) p (corner r (remaining i j))) : q=r := by
  apply triangle_eq_of_hinge_corners q r i j hij hi hj
  rw [← hi,← hj] at hr
  apply opposite_hinge_unique _ _ p _ _ hq hr
  · simpa only [hi] using hm i (remaining i j)
  · simpa only [hj] using hm j (remaining i j)

/-- Equal roots propagate over any graph of corresponding opposite hinges. -/
theorem hinge_graph_unique (G : Nat → Nat → Prop) (q r : Nat → Triangle Rat)
    (root : Nat) (hroot : q root=r root)
    (hm : ∀ i j, G i j → ∀ k l : Fin 3,
      sq (sub (corner (q j) l) (corner (q j) k))=
        sq (sub (corner (r j) l) (corner (r j) k)))
    (he : ∀ i j, G i j → ∃ a b c d : Fin 3, c≠d ∧
      corner (q i) a=corner (q j) c ∧ corner (q i) b=corner (q j) d ∧
      corner (r i) a=corner (r j) c ∧ corner (r i) b=corner (r j) d ∧
      Opposite (corner (q j) c) (corner (q j) d)
        (corner (q i) (remaining a b)) (corner (q j) (remaining c d)) ∧
      Opposite (corner (r j) c) (corner (r j) d)
        (corner (r i) (remaining a b)) (corner (r j) (remaining c d))) :
    ∀ j, Reach G root j → q j=r j := by
  intro j hj
  induction hj with
  | refl => exact hroot
  | @step i j hpath hg ih =>
    obtain ⟨a,b,c,d,hcd,hqa,hqb,hra,hrb,hqo,hro⟩ := he i j hg
    have hc : corner (q j) c=corner (r j) c := hqa.symm.trans ((congrArg (fun t => corner t a) ih).trans hra)
    have hd : corner (q j) d=corner (r j) d := hqb.symm.trans ((congrArg (fun t => corner t b) ih).trans hrb)
    rw [← ih] at hro
    exact placed_triangle_unique (q j) (r j) c d hcd hc hd (hm i j hg)
      (corner (q i) (remaining a b)) hqo hro

theorem frameMap_det (u v x y : Point Rat) (ε : Rat) (hu : sq u≠0)
    (hv : sq v=sq u) : det (frameMap u v ε x) (frameMap u v ε y)=ε*det x y := by
  have hh : ∀ a b c d : Rat, det (hinge v a b) (hinge v c d)=(a*d-b*c)*sq v := by
    intro a b c d
    unfold hinge det sq dot
    grind
  have he : dot u x*det u y-det u x*dot u y=sq u*det x y := by
    unfold sq dot det
    grind
  unfold frameMap
  rw [hh,hv]
  grind

/-- The explicit root normalization multiplies every oriented area by one sign. -/
theorem normalize_orient (s t : Triangle Rat) (hd : Nondegenerate s)
    (hg : RootGram s t) (a b c : Point Rat) :
    orient (normalize s t a) (normalize s t b) (normalize s t c)=
      (orient t.a t.b t.c / orient s.a s.b s.c)*orient a b c := by
  change det (sub (normalize s t b) (normalize s t a))
    (sub (normalize s t c) (normalize s t a))=_
  rw [normalize_difference,normalize_difference]
  exact frameMap_det _ _ _ _ _
    (nonzero_hinge_of_det (sub s.b s.a) (sub s.c s.a) hd) hg.1

theorem normalize_opposite (s t : Triangle Rat) (hd : Nondegenerate s)
    (hg : RootGram s t) (a b c d : Point Rat) (ho : Opposite a b c d) :
    Opposite (normalize s t a) (normalize s t b) (normalize s t c) (normalize s t d) := by
  have he := determinant_ratio_square (sub s.b s.a) (sub s.c s.a)
    (sub t.b t.a) (sub t.c t.a) hd hg
  have hsign : orient t.a t.b t.c / orient s.a s.b s.c=1 ∨
      orient t.a t.b t.c / orient s.a s.b s.c= -1 :=
    square_two_signs _ 1 (by simpa [orient,det,sub] using he)
  unfold Opposite
  rw [normalize_orient s t hd hg,normalize_orient s t hd hg]
  unfold Opposite at ho
  rcases hsign with h | h <;> rw [h] <;> grind

theorem rootGram_of_corner_metrics (q r : Triangle Rat)
    (hm : ∀ k l : Fin 3, sq (sub (corner q l) (corner q k))=
      sq (sub (corner r l) (corner r k))) : RootGram r q := by
  apply sameGram_of_three_sides
  · exact hm 0 1
  · exact hm 0 2
  · have heq : sub (sub q.b q.a) (sub q.c q.a)=sub q.b q.c := by
      apply Prod.ext <;> unfold sub <;> grind
    have her : sub (sub r.b r.a) (sub r.c r.a)=sub r.b r.c := by
      apply Prod.ext <;> unfold sub <;> grind
    rw [heq,her]
    exact hm 2 1

/-- Every connected component has one common rigid map fixed by its root. -/
theorem hinge_graph_normalize (F : Nat) (G : Nat → Nat → Prop)
    (q r : Nat → Triangle Rat) (root : Nat) (hroot : root<F)
    (hr : Nondegenerate (r root))
    (hm : ∀ i, i<F → ∀ k l : Fin 3,
      sq (sub (corner (q i) l) (corner (q i) k))=
        sq (sub (corner (r i) l) (corner (r i) k)))
    (he : ∀ i j, G i j → j<F ∧ ∃ a b c d : Fin 3, c≠d ∧
      corner (q i) a=corner (q j) c ∧ corner (q i) b=corner (q j) d ∧
      corner (r i) a=corner (r j) c ∧ corner (r i) b=corner (r j) d ∧
      Opposite (corner (q j) c) (corner (q j) d)
        (corner (q i) (remaining a b)) (corner (q j) (remaining c d)) ∧
      Opposite (corner (r j) c) (corner (r j) d)
        (corner (r i) (remaining a b)) (corner (r j) (remaining c d))) :
    ∀ j, Reach G root j →
      q j=mapTriangle (normalize (r root) (q root)) (r j) := by
  have hg := rootGram_of_corner_metrics (q root) (r root) (hm root hroot)
  apply hinge_graph_unique G q (fun j => mapTriangle (normalize (r root) (q root)) (r j)) root
  · exact (normalize_root _ _ hr hg).symm
  · intro i j hij k l
    rw [corner_map,corner_map,normalize_squared_distance _ _ hr hg]
    exact hm j (he i j hij).1 k l
  · intro i j hij
    obtain ⟨_,a,b,c,d,hcd,hqa,hqb,hra,hrb,hqo,hro⟩ := he i j hij
    refine ⟨a,b,c,d,hcd,hqa,hqb,?_,?_,hqo,?_⟩
    · simpa only [corner_map,hra]
    · simpa only [corner_map,hrb]
    · simpa only [corner_map] using normalize_opposite (r root) (q root) hr hg _ _ _ _ hro

#print axioms hinge_graph_unique
#print axioms normalize_opposite
#print axioms hinge_graph_normalize
end ConvexUnfolding.SectionJ.Development
