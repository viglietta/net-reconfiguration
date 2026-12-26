import ConvexUnfolding.Nets.Tables.H1GuardDisplacements

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Disk

open ConvexUnfolding
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ.Registered

noncomputable section

def curvature (j : Nat) (p : Nat → Q2) (H : Nat → Rat) (z : Nat) : Rat :=
  h1GuardOrientation j * starCurv p (h1Star z) H

def LocalStrain (p : Nat → Q2) (H : Nat → Rat) (u : Nat → Nat → Q2) : Prop :=
  ∀ q, q < templateFaces.length → ∀ a b : Fin 3,
    let z := HGT.corner (h1FaceAt q) a.val
    let w := HGT.corner (h1FaceAt q) b.val
    2 * dot (sub (p w) (p z)) (sub (u q w) (u q z)) = (H w-H z)*(H w-H z)

def Glued (N : Nat) (mask : List Bool) (j : Nat) (u : Nat → Nat → Q2) : Prop :=
  ∀ z, IsHelper z → ∀ w ∈ h1Neighbours z,
    KeptM N mask (guardLabel N j z) (guardLabel N j w) →
      u (h1LeftFace z w) z = u (h1LeftFace w z) z ∧
      u (h1LeftFace z w) w = u (h1LeftFace w z) w

def ScoreRows (j : Nat) (par : Nat → Nat) (p : Nat → Q2) (H : Nat → Rat) (r : Rat) : Prop :=
  (∀ t, t ∈ edgeTags → EdgeFires par t →
    h1PhysicalScore p (curvature j p H) t.1 t.2.1 1 (Anc par t.1) < -(r*r)/power 435) ∧
  (∀ t, t ∈ hubTags → HubFires par t →
    let sgn : Int := if t.1 == 1 then -1 else 1
    h1PhysicalScore p (curvature j p H) 3 4 sgn (Sec par t.1) < -(r*r)/power 435 ∧
    h1PhysicalScore p (curvature j p H) 3 14 sgn (Sec par t.1) < -(r*r)/power 435)

def Displacements (j : Nat) (par : Nat → Nat) (p : Nat → Q2) (u : Nat → Nat → Q2)
    (Γ : Rat) : Prop :=
  (∀ t, t ∈ edgeTags → EdgeFires par t →
    let a := t.1
    let b := t.2.1
    let v := fun f => Hol.ept (u f a) (u f b) h1EdgeLambda
    Γ < h1GuardOrientation j * det (sub (p b) (p a))
        (sub (v (h1LeftFace b a)) (v (h1LeftFace a b)))) ∧
  (∀ t, t ∈ hubTags → HubFires par t →
    let v := sub (u 38 3) (u 2 3)
    Γ < -(h1GuardOrientation j * det (sub (p 4) (p 3)) v) ∧
    Γ < -(h1GuardOrientation j * det (sub (p 14) (p 3)) v))

theorem footprint_nondegenerate (j : Nat) (hj : j < 13) (p : Nat → Q2)
    (hp : ∀ z, z < 71 → p z = fpPt (SectionC.FixedGuardData.guardVertex (guardSpec j) z)) :
    ∀ q, q < templateFaces.length → Nondegenerate (h1FaceTriangle p q) := by
  have him (w : Nat) (hw : w < 71) :
      p w = h1Image (h1GuardOrigin j) (h1GuardU j) (h1GuardV j) (h1TemplatePoint w) :=
    (hp w hw).trans (h1_footprint_image j w hj hw)
  intro f hf
  have hmem : h1FaceAt f ∈ templateFaces := by
    rw [h1FaceAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hf,Option.getD_some]
    exact List.getElem_mem hf
  have hlow := h1_reference_area_floor p j hj him _ hmem
  have hpos : 0 < 1 / power 338 := radius_pos 338
  change det2 (sub2 (p (h1FaceAt f).2.1) (p (h1FaceAt f).1))
    (sub2 (p (h1FaceAt f).2.2) (p (h1FaceAt f).1)) ≠ 0
  intro hz
  rw [hz,Rat.abs_zero] at hlow
  grind only

private theorem score_congr (p : Nat → Q2) (k l : Nat → Rat) (a b : Nat) (sgn : Int)
    (sel : Nat → Prop) (same : ∀ z, IsHelper z → k z = l z) :
    h1PhysicalScore p k a b sgn sel = h1PhysicalScore p l a b sgn sel := by
  unfold h1PhysicalScore
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  rw [same z (List.mem_range'_1.mp hz)]

theorem displacements (N : Nat) (mask : List Bool) (j : Nat) (hj : j < 13)
    (par : Nat → Nat) (hf : IsRimForest par) (hcut : GuardCut N mask j par)
    (p : Nat → Q2) (H : Nat → Rat) (u : Nat → Nat → Q2)
    (hp : ∀ z, z < 71 → p z = fpPt (SectionC.FixedGuardData.guardVertex (guardSpec j) z))
    (hn : ∀ q, q < templateFaces.length → Nondegenerate (h1FaceTriangle p q))
    (hs : LocalStrain p H u) (hgl : Glued N mask j u) (r Γ : Rat)
    (reserve : Γ ≤ r*r / power 436)
    (hmax : ∀ z, IsHelper z → curvature j p H z ≤ 64*(r*r))
    (scores : ScoreRows j par p H r) : Displacements j par p u Γ := by
  let eps := h1GuardOrientation j
  let k := fun z => eps * Hol.kap p u h1LeftFace z (h1Neighbours z)
  have heq (z : Nat) (hz : IsHelper z) : k z = curvature j p H z :=
    congrArg (eps*·) (h1_field_curvature p H u hn hs z hz)
  have hcomp (z : Nat) (hz : IsHelper z) (w : Nat) (hw : w ∈ h1Neighbours z) :=
    h1_local_spoke_compat p H u hn hs z hz w hw
  obtain ⟨ee,hh⟩ := scores
  constructor
  · intro t ht hfire a b v
    have hz : IsHelper a := h1_edge_tag_helper ht
    have hpar : par a = b := hfire.1
    have hnb := (h1_guard_neighbours a hz).2.1 _ (hf.1 a hz)
    rw [hpar] at hnb
    have hsize := h1_guard_edge_bound j hj p hp a b hz.2 ((h1_guard_neighbours a hz).2.2.2 b hnb).1
    let S := h1Subtree par a
    let e := sub (p b) (p a)
    let mass := Hol.lsum S k
    have hmass (z : Nat) (h : z ∈ S) : k z ≤ 64*(r*r) := by
      have hz' := ((h1_subtree_mem par a z).mp h).1
      rw [heq z hz']
      exact hmax z hz'
    have hlen : S.length ≤ 68 := Nat.le_trans (List.length_filter_le _ _) (by simp)
    have hcap : mass ≤ 68*(64*(r*r)) := Rat.le_trans (SectionK.RootMass.sum_bound S k _ hmass)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hlen)
        (Rat.mul_nonneg (by decide) (Asm.sqr_nonneg r)))
    have he := ee t ht hfire
    change h1PhysicalScore p (curvature j p H) a b 1 (Anc par a) < -(r*r)/power 435 at he
    rw [← score_congr p k (curvature j p H) a b 1 _ heq, ← h1_edge_score_q] at he
    have shift := h1_shift_q p u S a b h1EdgeLambda eps
    have hb := h1_edge_shift_reserve _ _ _ mass r he hsize.1 hsize.2 hcap shift
    have hol := h1_subtree_holonomy N mask j hj par hf hcut p u hgl
      (fun z h w h' _ => hcomp z h w h') a hz e (Hol.ept (p a) (p b) h1EdgeLambda)
    rw [hpar, Hol.phi_cut _ _ _ _ _ (hcomp a hz b hnb).1] at hol
    change Γ < eps * det e (sub (v (h1LeftFace b a)) (v (h1LeftFace a b)))
    change det e (sub (v (h1LeftFace b a)) (v (h1LeftFace a b))) =
      -Hol.qS p u h1LeftFace h1Neighbours S e _ at hol
    rw [hol]
    grind only
  · intro t ht hfire v
    let sgn : Int := if t.1 == 1 then -1 else 1
    have hpair := hh t ht hfire
    have row (y : Nat)
        (h : h1PhysicalScore p (curvature j p H) 3 y sgn (Sec par t.1) < -(r*r)/power 435) :
        Γ < -(eps * det (sub (p y) (p 3)) v) := by
      rw [← score_congr p k (curvature j p H) 3 y sgn _ heq,
        ← h1_hub_jump_score N mask j hj par hf hcut t.1 hfire.1 p u hgl
          (fun z h w h' _ => hcomp z h w h') eps y] at h
      have hle : (1:Rat)/power 436 ≤ 1/power 435 := by decide +kernel
      have hbig := Rat.mul_le_mul_of_nonneg_left hle (Asm.sqr_nonneg r)
      simp only [Rat.div_def,Rat.one_mul] at reserve hbig h
      dsimp only [v]
      grind only
    exact ⟨row 4 hpair.1,row 14 hpair.2⟩
end
end Bridge.Disk
