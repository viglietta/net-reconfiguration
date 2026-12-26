module

public import ConvexUnfolding.Nets.Canonical.WDepthTables
public import ConvexUnfolding.Nets.Canonical.WHeightBinding

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Perturbing the W run to the actual selected guard heights

The reference and nominal fields use identical source height. Their fixed
vertices differ by the bounded active guard profile. The depth certificate
controls the propagation of this difference through either assembly.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

def wSelectedHeight (x : W) (o : SectionD.BinarySourceAssembly.Output) (i : Nat) : Rat :=
  Ext.refH o (wOriginalLabel x i)

private theorem w_inc_control (a b a' b' ε : Rat)
    (ha : a.abs≤4) (hb : b.abs≤4) (hε : ε≤1)
    (hea : (a-a').abs≤ε) (heb : (b-b').abs≤ε) :
    (a-b).abs≤power 800 ∧ (a'-b').abs≤power 800 ∧ ((a-b)-(a'-b')).abs≤2*ε := by
  have h0 := abs_sub_le a b
  have hc : ((a-b)-(a'-b')).abs≤2*ε := by
    rw [show (a-b)-(a'-b')=(a-a')-(b-b') by grind]
    have := abs_sub_le (a-a') (b-b')
    grind
  have ht : (a'-b').abs≤(a-b).abs+((a-b)-(a'-b')).abs := by
    have h := abs_sub_le (a-b) ((a-b)-(a'-b'))
    rwa [show (a-b)-((a-b)-(a'-b'))=a'-b' by grind] at h
  have hP : (10:Rat)≤power 800 := by decide +kernel
  grind

theorem w_ratio_error (B K : Nat → Rat) (ε : Rat) (hε : 0≤ε) (huε : ε≤1)
    (hh : ∀ i, (K i).abs≤4) (he : ∀ i, i<946 → (K i-B i).abs≤ε)
    (fc : Nat → Tri3) (dep : Nat → Nat) (s : Step) (hs : wBoundStep fc dep s=true) :
    n1 (sub (zOf fc K s) (zOf fc B s))≤power 4100*ε := by
  have hs' := of_decide_eq_true hs
  obtain ⟨hu1,hu2,hv1,hv2,hu,hd1,hd2,_,_,ha,hb,hc,_⟩ := hs'
  have hab := w_inc_control _ _ _ _ ε (hh _) (hh _) huε (he _ hb) (he _ ha)
  have hac := w_inc_control _ _ _ _ ε (hh _) (hh _) huε (he _ hc) (he _ ha)
  let P := power 800
  have h := firstRatio_lip (uS fc s) (vS fc s) (incA fc B s) (incB fc B s)
    (incA fc K s) (incB fc K s) _ P (power_one_le _) hu1 hu2 hv1 hv2 hab.2.1 hac.2.1
      hab.1 hac.1 hu hd1 hd2
  have hin : (incA fc K s-incA fc B s).abs+(incB fc K s-incB fc B s).abs≤4*ε := by
    have ha : (incA fc K s-incA fc B s).abs≤2*ε := hab.2.2
    have hb : (incB fc K s-incB fc B s).abs≤2*ε := hac.2.2
    grind
  have hp : 0≤26*(P*P*P*P*P) := by decide +kernel
  have hscl := Rat.mul_le_mul_of_nonneg_left hin hp
  have hnum : 26*(P*P*P*P*P)*4≤power 4100 := by decide +kernel
  have hsum := Rat.mul_le_mul_of_nonneg_right hnum hε
  change n1 (sub (firstRatio _ _ _ _ _) (firstRatio _ _ _ _ _))≤_
  exact Rat.le_trans h (Rat.le_trans hscl (by grind))

theorem w_actual_ratio_error (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (fc : Nat → Tri3) (dep : Nat → Nat)
    (s : Step) (hs : wBoundStep fc dep s=true) :
    n1 (sub (zOf fc (wSelectedHeight x o) s) (zOf fc (hgt (wParameters x o)) s))≤
      power 4100*Perturb.heightError (srcN x) (srcT x) := by
  let ε := Perturb.heightError (srcN x) (srcT x)
  let K := wSelectedHeight x o
  let B := hgt (wParameters x o)
  have hT : 1≤srcT x := by rw [Interface.srcT_of_parse hx]; exact ReliefSelection.sourceT_pos src hx
  have hε := Perturb.heightError_bounds (srcN x) (srcT x) hT
  have hh (i : Nat) : (K i).abs≤4 :=
    (SectionI.TheoremT.refPoint_box H x src hx o hr (wOriginalLabel x i)).2.2
  have he (i : Nat) (hi : i<946) : (K i-B i).abs≤ε := w_height_error H x src hx o hr i hi
  exact w_ratio_error B K ε hε.1 hε.2.1 hh he fc dep s hs

theorem w_actual_field_budget (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (fc : Nat → Tri3) (dep : Nat → Nat)
    (ss : List Step) (hs : ∀ s∈ss, wBoundStep fc dep s=true) :
    NB (fieldRun fc (fun s => sub (zOf fc (wSelectedHeight x o) s)
      (zOf fc (hgt (wParameters x o)) s)) ss zeroF)
      (power 20000*Perturb.heightError (srcN x) (srcT x)) := by
  have hT : 1≤srcT x := by rw [Interface.srcT_of_parse hx]; exact ReliefSelection.sourceT_pos src hx
  have hε := (Perturb.heightError_bounds (srcN x) (srcT x) hT).1
  intro f k
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right (w_cap_le dep f) hε)
  apply w_depth_run fc dep _ _ hε ss zeroF
  · intro s hm
    exact ⟨hs s hm,w_actual_ratio_error H x src hx o hr fc dep s (hs s hm)⟩
  · intro g j
    rw [zeroF,n1_zero_pt]
    exact Rat.mul_nonneg (power_nonneg _) hε

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_actual_field_budget
