module

public import ConvexUnfolding.Nets.Tables.H1ActualFan
public import ConvexUnfolding.Nets.Tables.H1HolonomyScores
public import ConvexUnfolding.Nets.Tables.H1GuardAreas
public import ConvexUnfolding.Nets.Tables.RootMassMagnitude

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The actual first-order field has the two hub displacements and the cut-edge
displacement forced by the selected tags, in the positively oriented guard
frame. Both bounds use the reference heights at the selected finite tilt.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionC ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.H1Cert ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

private theorem h1_score_congr (p : Nat → Q2) (k l : Nat → Rat) (a b : Nat) (sgn : Int)
    (sel : Nat → Prop) (h : ∀ z, IsHelper z → k z=l z) :
    h1PhysicalScore p k a b sgn sel=h1PhysicalScore p l a b sgn sel := by
  unfold h1PhysicalScore
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  rw [h z (List.mem_range'_1.mp hz)]

set_option maxRecDepth 8192 in
theorem h1_edge_tag_helper {t} (ht : t∈edgeTags) : IsHelper t.1 := by
  have all : edgeTags.all (fun t => decide (3≤t.1 ∧ t.1<71))=true := by decide +kernel
  change 3≤t.1 ∧ t.1<71
  exact of_decide_eq_true (List.all_eq_true.mp all t ht)

set_option maxRecDepth 8192 in
theorem h1_coordinate_budget : (List.range 13).all (fun j => (List.range 71).all (fun z =>
    let p := fpPt (SectionC.FixedGuardData.guardVertex (guardSpec j) z)
    decide (-2≤p.1 ∧ p.1≤2 ∧ -2≤p.2 ∧ p.2≤2)))=true := by decide +kernel

theorem h1_guard_edge_bound (j : Nat) (hj : j<13) (p : Nat → Q2)
    (hp : ∀ z, z<71 → p z=fpPt (SectionC.FixedGuardData.guardVertex (guardSpec j) z))
    (x y : Nat) (hx : x<71) (hy : y<71) : 0≤sq (sub (p y) (p x)) ∧ sq (sub (p y) (p x))≤32 := by
  have h (z : Nat) (hz : z<71) := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    h1_coordinate_budget j (List.mem_range.mpr hj)) z (List.mem_range.mpr hz))
  have hx' := h x hx
  have hy' := h y hy
  rw [←hp x hx] at hx'
  rw [←hp y hy] at hy'
  have scalar (a b : Rat) (ha : -2≤a) (ha' : a≤2) (hb : -2≤b) (hb' : b≤2) :
      (a-b)*(a-b)≤16 := by
    have hmult := Rat.mul_nonneg (a:=4-(a-b)) (b:=4+(a-b)) (by grind only) (by grind only)
    grind only
  have s1 := scalar _ _ hy'.1 hy'.2.1 hx'.1 hx'.2.1
  have s2 := scalar _ _ hy'.2.2.1 hy'.2.2.2 hx'.2.2.1 hx'.2.2.2
  have n1 := Asm.sqr_nonneg ((p y).1-(p x).1)
  have n2 := Asm.sqr_nonneg ((p y).2-(p x).2)
  simp only [sq,dot,sub]
  grind only

noncomputable section
theorem h1_actual_guard_displacements (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (ho : Con.reference coeffHeight x=some o)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FirstOrderField (Labels.recordInput x mask).length
      (DeterministicTreeChecker.parent (Labels.recordInput x mask)) (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) q (Labels.recordHeight x o mask) U)
    (j : Nat) (hj : j<13) (hc : GuardConnected (srcN x) mask j)
    (par : Nat → Nat) (hf : IsRimForest par) (hcut : GuardCut (srcN x) mask j par) :
    let N := srcN x
    let P := h1RawTriangle (refP o) N
    let Q := fun f => permute (ord f) (q (exteriorTreeFace x mask f))
    let V := exteriorFrameField (P (guardOff j)) (Q (guardOff j)) x mask ord U
    let u := h1GuardUField j V
    let p := fun w => refP o (guardLabel N j w)
    let eps := h1GuardOrientation j
    (∀ t, t∈edgeTags → EdgeFires par t →
      let a := t.1
      let b := t.2.1
      let v := fun f => Hol.ept (u f a) (u f b) h1EdgeLambda
      rowGap x < eps*det (sub (p b) (p a)) (sub (v (h1LeftFace b a)) (v (h1LeftFace a b)))) ∧
    (∀ t, t∈hubTags → HubFires par t →
      let v := sub (u 38 3) (u 2 3)
      rowGap x < -(eps*det (sub (p 4) (p 3)) v) ∧ rowGap x < -(eps*det (sub (p 14) (p 3)) v)) := by
  intro N P Q V u p eps
  let r := (h1GuardSign j : Rat)*h1GuardRho j (inputParameters x)
  let k := fun z => eps*Hol.kap p u h1LeftFace z (h1Neighbours z)
  let k' := fun z => eps*starCurv p (h1Star z) (fun w => refH o (guardLabel N j w))
  have heq (z : Nat) (hz : IsHelper z) : k z=k' z :=
    congrArg (eps*·) (h1_actual_field_kappa x src hx o ho mask hr q hq ord hord U hU.2 j hj hc z hz)
  obtain ⟨hn,hs⟩ := h1_actual_local_geometry x src hx o ho mask hr q hq ord hord U hU.2 j hj hc
  have hgl := h1_actual_spoke_glued x src hx mask hr ord hord U hU.1 (P (guardOff j)) (Q (guardOff j)) j hj
  have hcomp (z : Nat) (hz : IsHelper z) (w : Nat) (hw : w∈h1Neighbours z) :=
    h1_local_spoke_compat p (fun v => refH o (guardLabel N j v)) u hn hs z hz w hw
  have hp (z : Nat) (hz : z<71) : p z=fpPt (SectionC.FixedGuardData.guardVertex (guardSpec j) z) :=
    (actual_footprint coeffHeight x src hx o ho) _ (h1_guard_vertex_lt j z hj hz)
  obtain ⟨ee,hh⟩ := h1_actual_physical_scores coeffHeight x src hx o ho j hj
  have reserve := h1_row_reserve x src hx j
  change rowGap x≤r*r/power 436 at reserve
  constructor
  · intro t ht hfire a b v
    have hz : IsHelper a := h1_edge_tag_helper ht
    have hpar : par a=b := hfire.1
    have hnb := (h1_guard_neighbours a hz).2.1 _ (hf.1 a hz)
    rw [hpar] at hnb
    have hsize := h1_guard_edge_bound j hj p hp a b hz.2 ((h1_guard_neighbours a hz).2.2.2 b hnb).1
    let S := h1Subtree par a
    let e := sub (p b) (p a)
    let mass := Hol.lsum S k
    have hmass (z : Nat) (h : z∈S) : k z≤64*(r*r) := by
      have hz' := ((h1_subtree_mem par a z).mp h).1
      rw [heq z hz']
      exact (h1_actual_positive_kappa coeffHeight x src hx o ho j z hj hz').2
    have hlen : S.length≤68 := Nat.le_trans (List.length_filter_le _ _) (by simp)
    have hcap : mass≤68*(64*(r*r)) := Rat.le_trans (SectionK.RootMass.sum_bound S k _ hmass)
      (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hlen) (Rat.mul_nonneg (by decide) (Asm.sqr_nonneg r)))
    have he := ee par t ht hfire
    change h1PhysicalScore p k' a b 1 (Anc par a) < -(r*r)/power 435 at he
    rw [←h1_score_congr p k k' a b 1 _ heq,←h1_edge_score_q] at he
    have shift := h1_shift_q p u S a b h1EdgeLambda eps
    have hb := h1_edge_shift_reserve _ _ _ mass r he hsize.1 hsize.2 hcap shift
    have hol := h1_subtree_holonomy N mask j hj par hf hcut p u hgl (fun z h w h' _ => hcomp z h w h') a hz e (Hol.ept (p a) (p b) h1EdgeLambda)
    rw [hpar,Hol.phi_cut _ _ _ _ _ (hcomp a hz b hnb).1] at hol
    change rowGap x<eps*det e (sub (v (h1LeftFace b a)) (v (h1LeftFace a b)))
    change det e (sub (v (h1LeftFace b a)) (v (h1LeftFace a b))) = -Hol.qS p u h1LeftFace h1Neighbours S e _ at hol
    rw [hol]
    grind only
  · intro t ht hfire v
    let sgn : Int := if t.1==1 then -1 else 1
    have hpair := hh par t ht hfire
    have row (y : Nat) (h : h1PhysicalScore p k' 3 y sgn (Sec par t.1)< -(r*r)/power 435) :
        rowGap x < -(eps*det (sub (p y) (p 3)) v) := by
      rw [←h1_score_congr p k k' 3 y sgn _ heq,
        ←h1_hub_jump_score N mask j hj par hf hcut t.1 hfire.1 p u hgl (fun z h w h' _ => hcomp z h w h') eps y] at h
      have hle : (1:Rat)/power 436≤1/power 435 := by decide +kernel
      have hbig := Rat.mul_le_mul_of_nonneg_left hle (Asm.sqr_nonneg r)
      simp only [Rat.div_def,Rat.one_mul] at reserve hbig h
      dsimp only [v]
      grind only
    exact ⟨row 4 hpair.1,row 14 hpair.2⟩
end
end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_actual_guard_displacements
