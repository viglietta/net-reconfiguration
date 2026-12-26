import Bridge.GuardMetric

namespace Bridge.GuardLocal
open ConvexUnfolding BinaryTarget TriangleSemantics PlaneRigidity RationalArea MaskAdapter
open RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate
open SectionI SectionI.TheoremT SectionI.PropW SectionI.Val SectionI.Fib.CT SectionI.Fib.RT
open SectionJ.Fib SectionC.DyadicBounds
open SectionJ.TheoremT (hinge_sq_ne tree_radius16 absEta_bound absEta_n1)
open DeterministicTreeChecker (parent left right)
open Chain.Cuts (coeff rate)
open GuardTree GuardErrors GuardMetric
noncomputable section
set_option maxHeartbeats 750000

variable {D : Data} {M : Mesh} {h : List Bool} {P Q : Nat → Q3} {C A k d : Nat}
  {L X : Nat → Triangle Rat}
  (parsed : meshFromData D = some M) (route : RouteValid M h (traversal M h))
  (close : Close D P Q C A k) (box : ∀ i, i < (points D).length → RBox (P i))
  (ref : RefTreeGeometry (trIn M h) (flat D M h P) L)
  (nd : ∀ i, i < trF M h → Nondegenerate (L i))

include parsed route box ref in
theorem edge_le (i : Nat) (hi : i < trF M h) (j : Fin 3) :
    n1 (sub (corner (L i) j) (L i).a) ≤ 16 := by
  have b (a : Fin 3) := box _ (raw parsed route i hi a).1
  exact n1_le_16_of_sq _ _ (ref.2.1 i hi 0 j) (distance (b 0) (b j)).1

include parsed route close box ref nd in
theorem expansion (body : Unfolding (trIn M h) X)
    (sign : ∀ i, i < trF M h → (0 < orient (L i).a (L i).b (L i).c ↔
      0 < orient (X i).a (X i).b (X i).c))
    (enough : Enough M.faces.length C A k d)
    (i : Nat) (hi : i < trF M h) :
    n1 (GuardExpansion.diff L X (height D M h P) (t k) i) ≤
      power (precision M.faces.length C A) * (t k * t k) := by
  have lim (j : Fin 3) := (raw parsed route i hi j).1
  obtain ⟨u,a⟩ := distance (box _ (lim 0)) (box _ (lim 1))
  obtain ⟨v,b⟩ := distance (box _ (lim 0)) (box _ (lim 2))
  obtain ⟨U,α⟩ := close.edge_error (lim 0) (lim 1)
  obtain ⟨V,β⟩ := close.edge_error (lim 0) (lim 2)
  obtain ⟨s,m,r⟩ := metric ref i hi
  obtain ⟨S,T⟩ := gaps parsed route close ref i hi (nd i hi)
  obtain ⟨e,tiny⟩ := small enough
  have phys := actual parsed route close body i hi
  exact Rat.le_trans (GuardRatio.error _ _ _ _ _ _ _ _ _ _ _ _ _ _ 16 _ _ s m r phys
    (sign i hi) (by decide) (Rat.le_trans u (by decide)) (Rat.le_trans v (by decide)) a b
    (radius_pos _) S (radius_pos _) T (Rat.le_of_lt (t_pos k)) (t_le k) (below A k)
    e U V α β tiny) (grade _ _ _ _)

private theorem count_le (F : Nat) : PB (F : Rat) F := by
  induction F with
  | zero => exact ⟨by decide,by decide⟩
  | succ F ih =>
    push_cast
    exact pb_add F ih pb_one

include parsed route close box ref nd in
theorem estimates (body : Unfolding (trIn M h) X)
    (anchor : (L 0).a = (0,0))
    (sign : ∀ i, i < trF M h → (0 < orient (L i).a (L i).b (L i).c ↔
      0 < orient (X i).a (X i).b (X i).c))
    (enough : Enough M.faces.length C A k d) :
    GuardExpansion.Local M h L X (height D M h P) (precision M.faces.length C A) (t k) := by
  let F := trF M h
  let J := trIn M h
  let a := precision M.faces.length C A
  have size : F = M.faces.length := (trF_eq _ _).trans route.2.1
  have large : 16 ≤ power a := (pb_mono a pb_16 (by unfold a precision; omega)).2
  have edge16 := edge_le parsed route box ref
  have hinge (i : Nat) (hi : i < F) : n1 (hingeVec L i) ≤ 16 := edge16 i hi 1
  have hingeMin (i : Nat) (hi : i < F) : radius (4*(2*C)) ≤ sq (hingeVec L i) := by
    change _ ≤ sq (sub (L i).b (L i).a)
    rw [(metric ref i hi).1]
    exact (gaps parsed route close ref i hi (nd i hi)).1
  have ratios (i : Nat) (hi : i < F) : HasRatio (L i) (coeff L i) :=
    zOf_ratio _ _ _ (hinge_sq_ne _ (nd i hi))
  have Hmin (i : Nat) (hi : i < F) :
      radius (6*(2*C)) ≤ (det (sub (L i).b (L i).a) (sub (L i).c (L i).a)).abs := by
    obtain ⟨s,m,r⟩ := metric ref i hi
    rw [GuardRatio.abs_eq s m r]
    exact (gaps parsed route close ref i hi (nd i hi)).2
  constructor
  · exact (pb_mono a (count_le F) (by unfold a precision; omega)).2
  · intro i hi j
    exact Rat.le_trans (tree_radius16 _ _ _ _ _ ref.1 anchor edge16 i hi j)
      (pb_mono a (pb_mul pb_16 (count_le F)) (by unfold a precision; omega)).2
  · exact fun i hi => Rat.le_trans (hinge i hi) large
  · intro i hi j
    exact Rat.le_trans (n1_cornerZ_zOf_le _ _ _ _ (hinge i hi)
      (edge16 i hi 2) (radius_pos _) (hingeMin i hi) j)
      (pb_mono a (ZcC_16 (2*C)) (by unfold a precision; omega)).2
  · intro i lo hi
    have lt := (ref.1 i lo hi).1
    have eq := hinge_recurrence _ _ _ _ _ _ ref.1 ratios i lo hi
    have b := wf_cinv_le _ _ _ _ _ eq (hinge i hi) (hinge _ (Nat.lt_trans lt hi))
      (radius_pos _) (hingeMin i hi)
    exact Rat.le_trans b.2 (pb_mono a (WiC_16 (2*C)) (by unfold a precision; omega)).2
  · intro i hi
    have z (j : Fin 3) := box _ (raw parsed route i hi j).1
    have e := absEta_bound _ _ _ _ _ _ _ (hinge i hi) (edge16 i hi 2)
      (distance (z 0) (z 1)).2 (distance (z 0) (z 2)).2 (radius_pos _) (hingeMin i hi)
      (radius_pos _) (Hmin i hi)
    rw [absEta_n1] at e
    exact Rat.le_trans e (pb_mono a (HetaC_16 (2*C)) (by unfold a precision; omega)).2
  · exact expansion parsed route close box ref nd body sign enough

end
end Bridge.GuardLocal
