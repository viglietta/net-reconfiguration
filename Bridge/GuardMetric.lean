import Bridge.GuardErrors

namespace Bridge.GuardMetric
open ConvexUnfolding BinaryTarget TriangleSemantics PlaneRigidity RationalArea
open MaskAdapter MaskPermutation ConnectedDevelopment AffineNormalization
open RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate
open SectionI SectionI.TheoremT SectionI.PropW SectionI.Val SectionI.Fib.CT SectionI.Fib.RT
open SectionJ.Fib SectionJ.Development SectionC.DyadicBounds
open SectionJ.TheoremT (sq_pos_of_det_ne abs_eq_neg_of_nonpos)
open Chain.Registered (physical)
open GuardTree GuardErrors
noncomputable section
set_option maxHeartbeats 700000

theorem distance {a b : Q3} (ha : RBox a) (hb : RBox b) :
    n1 (edge a b) ≤ 8 ∧ (b.z-a.z).abs ≤ 16 := by
  have h1 := abs_diff_le _ _ _ ha.1 hb.1
  have h2 := abs_diff_le _ _ _ ha.2.1 hb.2.1
  have h3 := abs_diff_le _ _ _ ha.2.2 hb.2.2
  simp only [edge,n1]
  constructor <;> grind only

theorem gap {a b c : Q3} {C : Nat} (ha : PtBits a C) (hb : PtBits b C) (hc : PtBits c C)
    (ne : det (edge a b) (edge a c) ≠ 0) :
    radius (4*(2*C)) ≤ sq (edge a b) ∧ radius (6*(2*C)) ≤ (det (edge a b) (edge a c)).abs := by
  have s : 0 < sq (edge a b) := sq_pos_of_det_ne _ _ ne
  constructor
  · rw [show 4*(2*C) = 8*C by omega]
    exact sq2_gap _ _ _ _ _ ha.1 hb.1 ha.2.1 hb.2.1 s
  apply Rat.le_trans (radius_mono (6*C) _ (by omega))
  have aux {u v : Q3} (hu : PtBits u C) (hv : PtBits v C)
      (pos : 0 < det (edge a u) (edge a v)) : radius (6*C) ≤ det (edge a u) (edge a v) :=
    det2_gap _ _ _ _ _ _ _ ha.1 hu.1 hv.1 ha.2.1 hu.2.1 hv.2.1 pos
  by_cases pos : 0 < det (edge a b) (edge a c)
  · rw [Rat.abs_of_nonneg (Rat.le_of_lt pos)]
    exact aux hb hc pos
  · have rev : det (edge a c) (edge a b) = -det (edge a b) (edge a c) := by
      unfold det
      grind only
    rw [abs_eq_neg_of_nonpos _ (by grind only),← rev]
    exact aux hc hb (by grind only)

private theorem spatial (x : Triangle Rat) (s : Rat) (u v w : Q3)
    (h : Develops x ⟨scaleZ s u,scaleZ s v,scaleZ s w⟩) :
    GuardRatio.Gram (sub x.b x.a) (sub x.c x.a) (edge u v) (edge u w)
      (v.z-u.z) (w.z-u.z) (s*s) := by
  obtain ⟨a,b,c⟩ := develops_realizes x _ 1 h
  simp only [embed_self,spatialData,sideU,sideV,sq3,dot3,sub3,scaleZ] at a b c
  constructor <;> simp only [a,b,c,edge] <;> simp only [sq,dot] <;> grind only

variable {D : Data} {M : Mesh} {h : List Bool} {P Q : Nat → Q3} {C A k : Nat}
  {L X : Nat → Triangle Rat}
  (parsed : meshFromData D = some M) (route : RouteValid M h (traversal M h))
  (close : Close D P Q C A k)

include parsed route in
theorem raw (i : Nat) (hi : i < trF M h) (j : Fin 3) :
    labs D M h i j < (points D).length ∧
    spatialCorner (DeterministicTreeChecker.face (trIn M h) i) j =
      pointAt (points D) (labs D M h i j) := by
  obtain ⟨bound,eq⟩ := physical parsed route i hi j
  rw [labs,labT,eq,SectionJ.Labels.label_of_point _ _ parsed _ bound]
  exact ⟨bound,rfl⟩

include parsed route close in
theorem actual (body : Unfolding (trIn M h) X) (i : Nat) (hi : i < trF M h) :
    let R := fun j => Q (labs D M h i j)
    GuardRatio.Gram (sub (X i).b (X i).a) (sub (X i).c (X i).a)
      (edge (R 0) (R 1)) (edge (R 0) (R 2)) ((R 1).z-(R 0).z) ((R 2).z-(R 0).z) (t k) := by
  intro R
  let f := DeterministicTreeChecker.face (trIn M h) i
  have atPoint (j : Fin 3) : spatialCorner f j = scaleZ (Con.squeezeOf k) (R j) := by
    obtain ⟨b,e⟩ := raw parsed route i hi j
    exact e.trans (close.actual _ b)
  apply spatial
  rw [← atPoint 0,← atPoint 1,← atPoint 2]
  exact body.2.1 i hi

theorem metric (ref : RefTreeGeometry (trIn M h) (flat D M h P) L)
    (i : Nat) (hi : i < trF M h) :
    let R := fun j => P (labs D M h i j)
    SameGram (edge (R 0) (R 1)) (edge (R 0) (R 2))
      (sub (L i).b (L i).a) (sub (L i).c (L i).a) := by
  intro R
  let r : Triangle Rat := ⟨flat D M h P i 0,flat D M h P i 1,flat D M h P i 2⟩
  have e (j : Fin 3) : corner r j = flat D M h P i j := by
    rcases fin3_cases j with rfl|rfl|rfl <;> rfl
  apply rootGram_of_corner_metrics (L i) r
  intro x y
  rw [e,e]
  exact ref.2.1 i hi x y

include parsed route close in
theorem gaps (ref : RefTreeGeometry (trIn M h) (flat D M h P) L)
    (i : Nat) (hi : i < trF M h) (nd : Nondegenerate (L i)) :
    let R := fun j => P (labs D M h i j)
    radius (4*(2*C)) ≤ sq (edge (R 0) (R 1)) ∧
      radius (6*(2*C)) ≤ (det (edge (R 0) (R 1)) (edge (R 0) (R 2))).abs := by
  intro R
  obtain ⟨s,m,r⟩ := metric ref i hi
  have bit (j : Fin 3) : PtBits (R j) C := close.bits _ (raw parsed route i hi j).1
  apply gap (bit 0) (bit 1) (bit 2)
  intro bad
  have e := GuardRatio.area_eq s m r
  rw [bad,Rat.zero_mul] at e
  exact nd ((Rat.mul_eq_zero.mp e).elim id id)

end
end Bridge.GuardMetric
