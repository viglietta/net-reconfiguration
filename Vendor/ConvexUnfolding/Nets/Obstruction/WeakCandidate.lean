module

public import ConvexUnfolding.Nets.Unfoldings.GraphRigidity
public import ConvexUnfolding.Nets.Unfoldings.CandidateSoundness
public import ConvexUnfolding.Nets.Strong.HingeContact

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Pairwise weak geometry in the deterministic frame before global acceptance

Two opposite-sided realizations of one valid record tree agree after root
normalization even if the full tree overlaps elsewhere. Thus disjointness of
a particular pair can be certified in the one actual candidate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.CandidateGeometry

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.AffineNormalization
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.SectionI.TheoremT

theorem unfolding_pair_iff (I : DeterministicTreeChecker.Input) (hv : DeterministicTreeChecker.InputValid I)
    (q r : Nat → Triangle Rat) (hq : Unfolding I q) (hr : Unfolding I r)
    (i j : Nat) (hi : i<I.length) (hj : j<I.length) :
    InteriorsDisjoint (q i) (q j) ↔ InteriorsDisjoint (r i) (r j) := by
  let d := fun i => spatialData (DeterministicTreeChecker.face I i) (DeterministicTreeChecker.area I i)
  have valid (k : Nat) (hk : k<I.length) : ValidMetric (d k) := spatialData_valid _ _ (hv.2.1 k hk).2
  have delta (k : Nat) (hk : k<I.length) : (d k).delta≠0 := (hv.2.1 k hk).2.1
  have qm (k : Nat) (hk : k<I.length) : Realizes (q k) (d k) := develops_realizes _ _ _ (hq.2.1 k hk)
  have rm (k : Nat) (hk : k<I.length) : Realizes (r k) (d k) := develops_realizes _ _ _ (hr.2.1 k hk)
  have hn := metric_nondegenerate (r 0) (d 0) (valid 0 hv.1) (delta 0 hv.1) (rm 0 hv.1)
  have hg : RootGram (r 0) (q 0) := by
    obtain ⟨ha,hb,hc⟩ := rm 0 hv.1
    obtain ⟨ha',hb',hc'⟩ := qm 0 hv.1
    exact ⟨ha'.trans ha.symm,hb'.trans hb.symm,hc'.trans hc.symm⟩
  let Z := normalize (r 0) (q 0)
  let S := fun k => mapTriangle Z (r k)
  have hOpp : HingeOpposite I.length (DeterministicTreeChecker.parent I)
      (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) S := by
    intro k hk0 hk
    have hh := Development.normalize_opposite (r 0) (q 0) hn hg _ _ _ _ (hr.2.2 k hk0 hk)
    simp only [S,corner_map]
    simpa only [mapTriangle,Z] using hh
  have he := rooted_unique_opp I.length (DeterministicTreeChecker.parent I)
    (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) q S d
    (normalize_root (r 0) (q 0) hn hg).symm hq.1
    (tree_map _ _ _ _ r Z hr.1) (fun k hk0 hk => (hv.2.2 k hk0 hk).2.1) qm
    (fun k hk => realizes_normalize _ _ _ _ hn hg (rm k hk))
    (fun k hk => metric_nondegenerate _ _ (valid k hk) (delta k hk) (qm k hk)) hq.2.2 hOpp
  rw [he i hi,he j hj]
  exact normalize_disjoint _ _ _ _ hn hg

theorem candidate_pair_iff (I : DeterministicTreeChecker.Input) (hv : DeterministicTreeChecker.InputValid I)
    (q : Nat → Triangle Rat) (hq : Unfolding I q) (i j : Nat) (hi : i<I.length) (hj : j<I.length) :
    InteriorsDisjoint (q i) (q j) ↔ InteriorsDisjoint (DeterministicTreeChecker.candidate I i)
      (DeterministicTreeChecker.candidate I j) :=
  unfolding_pair_iff I hv q _ hq (Development.candidate_unfolding_of_valid I hv) i j hi hj

theorem separated_shared_edge (a b c d : Point Rat) (ho : Opposite a b c d) :
    InteriorsDisjoint (⟨a,b,c⟩ : Triangle Rat) ⟨a,b,d⟩ := by
  intro p ⟨hp,hp'⟩
  obtain ⟨w,u,v,_,_,hv,hs,hp⟩ := hp
  obtain ⟨w',u',v',_,_,hv',hs',hp'⟩ := hp'
  have h1 := SectionI.Strong.HingeContact.orient_comb a b c w u v hs
  have h2 := SectionI.Strong.HingeContact.orient_comb a b d w' u' v' hs'
  rw [←hp] at h1
  rw [←hp'] at h2
  rcases ho with ⟨hc,hd⟩|⟨hc,hd⟩
  · have := Rat.mul_pos hv hc
    have := Rat.mul_pos hv' (show 0 < -orient a b d by grind)
    grind
  · have := Rat.mul_pos hv (show 0 < -orient a b c by grind)
    have := Rat.mul_pos hv' hd
    grind

/-- Each parent hinge is disjoint in the actual unfolding before acceptance. -/
theorem unfolding_parent_pair (I : DeterministicTreeChecker.Input) (hv : DeterministicTreeChecker.InputValid I)
    (q : Nat → Triangle Rat) (hq : Unfolding I q) (k : Nat) (h0 : 0<k) (hk : k<I.length) :
    InteriorsDisjoint (q (DeterministicTreeChecker.parent I k)) (q k) := by
  let t := q (DeterministicTreeChecker.parent I k)
  let l := DeterministicTreeChecker.left I k
  let r := DeterministicTreeChecker.right I k
  let c := corner t (remaining l r)
  obtain ⟨_,ha,hb⟩ := hq.1 k h0 hk
  have he : hingeView t l r=⟨(q k).a,(q k).b,c⟩ := by
    change (⟨corner t l,corner t r,c⟩ : Triangle Rat)=_
    rw [ha,hb]
  intro p ⟨hs,ht⟩
  have h := (hingeView_interior t l r (hv.2.2 k h0 hk).2.1 p).mpr hs
  rw [he] at h
  exact separated_shared_edge _ _ _ _ (hq.2.2 k h0 hk) p ⟨h,ht⟩

end ConvexUnfolding.SectionJ.CandidateGeometry

#print axioms ConvexUnfolding.SectionJ.CandidateGeometry.candidate_pair_iff

#print axioms ConvexUnfolding.SectionJ.CandidateGeometry.unfolding_parent_pair
