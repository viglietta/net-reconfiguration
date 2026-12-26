import Bridge.WithinHeights

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

open SingleCut
open Chain.Cuts hiding Table
open SectionI.Interface SectionC.DyadicBounds
variable {n : Nat} (I : Instance n) (p q H : Nat)

private theorem w_delta_row (fc : Nat → Tri3) (D : Nat → Nat → Point Rat) (ε : Rat)
    (he : 0≤ε) (hd : NB D (power 20000*ε)) (c : Nat) :
    (rowC fc D c).abs≤power 30000*ε := by
  let M := power 20000*ε
  have hM : 0≤M := Rat.mul_nonneg (power_nonneg _) he
  have hdiff (a i b j : Nat) : n1 (sub (cpt fc a i) (cpt fc b j))≤2*power 800 := by
    have h := n1_sub_le (cpt fc a i) (cpt fc b j)
    have := w_flat_point_bound fc a i
    have := w_flat_point_bound fc b j
    grind
  have hh := rowVal_bound fc D M hd (dA c) (dB c) (dI c) (dJ c) (dAf c) (dK c) (dSg c)
  let f := if dAf c=0 then dA c else dB c
  have he1 := hdiff f ((dK c+1)%3) f (dK c)
  have he2 := hdiff (dB c) (dJ c) (dA c) (dI c)
  have hb : 2*M*(n1 (sub (cpt fc f ((dK c+1)%3)) (cpt fc f (dK c)))+
    n1 (sub (cpt fc (dB c) (dJ c)) (cpt fc (dA c) (dI c))))≤2*M*(4*power 800) :=
    Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
  have hc : 2*power 20000*(4*power 800)≤power 30000 := by decide +kernel
  have hh' := Rat.mul_le_mul_of_nonneg_right hc he
  exact Rat.le_trans hh (Rat.le_trans hb (by dsimp only [M] at *; grind))

private theorem w_virtual_axes : vrListA.all (fun v => decide (n1 (vrQ v)≤power 800))=true := by
  decide +kernel

private theorem w_delta_virtual (D : Nat → Nat → Point Rat) (ε : Rat) (he : 0≤ε)
    (hd : NB D (power 20000*ε)) (v : VRow) (hv : v∈vrListA) :
    (vrC D v).abs≤power 30000*ε := by
  let M := power 20000*ε
  have hM : 0≤M := Rat.mul_nonneg (power_nonneg _) he
  have hq : n1 (vrQ v)≤power 800 := of_decide_eq_true (List.all_eq_true.mp w_virtual_axes v hv)
  have hdif : n1 (sub (D v.2.1 v.2.2.2.1) (D v.1 v.2.2.1))≤2*M := by
    have h := n1_sub_le (D v.2.1 v.2.2.2.1) (D v.1 v.2.2.1)
    have h1 : n1 (D v.2.1 v.2.2.2.1)≤M := hd _ _
    have h2 : n1 (D v.1 v.2.2.1)≤M := hd _ _
    grind
  have h := compRow_bound (vrQ v) (0,0) (0,0) _ (2*M) (by rw [n1_zero_pt]; grind) hdif
  rw [n1_zero_pt,Rat.add_zero] at h
  have hs := Rat.mul_le_mul_of_nonneg_left hq (show 0≤2*M by grind)
  have hc : 2*power 20000*power 800≤power 30000 := by decide +kernel
  have hb := Rat.mul_le_mul_of_nonneg_right hc he
  exact Rat.le_trans h (Rat.le_trans hs (by dsimp only [M] at *; grind))

private theorem w_keep_margin (N T : Nat) (hT : 1≤T) (a δ : Rat)
    (ha : rowMargin T≤a) (he : δ.abs≤power 30000*Perturb.heightError N T) :
    rowMargin T/2<a+δ := by
  have hn := (Perturb.heightError_bounds N T hT).1
  have hnum : 2*power 30000≤power 60000 := by decide +kernel
  have hc := Rat.mul_le_mul_of_nonneg_right hnum hn
  have hb := Perturb.heightError_margin N T hT
  have := neg_abs_le δ
  grind

variable {I p q} {L : Nat} (fine : Chain.Precision I.problem p q L)
include fine

theorem actual_row (w : Table) (c : Nat)
    (hc : rowMargin (Padded.T I.problem) ≤ rowC w.fc (idealField I p q w) c) :
    rowMargin (Padded.T I.problem)/2 < rowC w.fc (computed w I p q H) c := by
  have hT : 1 ≤ Padded.T I.problem := LoadScale.positive _ _ _
  have hn := (Perturb.heightError_bounds (Padded.count I.problem) _ hT).1
  rw [computed,fieldAt_perturb w.fc w.steps (hgt (θ I p q)) (heights I p q H),rowC_add]
  exact w_keep_margin _ _ hT _ _ hc (w_delta_row w.fc _ _ hn (budget H fine w) c)

theorem actual_virtual (w : Table) (v : VRow) (hv : v ∈ vrListA)
    (hc : rowMargin (Padded.T I.problem) ≤ vrC (idealField I p q w) v) :
    rowMargin (Padded.T I.problem)/2 < vrC (computed w I p q H) v := by
  have hT : 1 ≤ Padded.T I.problem := LoadScale.positive _ _ _
  have hn := (Perturb.heightError_bounds (Padded.count I.problem) _ hT).1
  rw [computed,fieldAt_perturb w.fc w.steps (hgt (θ I p q)) (heights I p q H),vrC_add]
  exact w_keep_margin _ _ hT _ _ hc (w_delta_virtual _ _ hn (budget H fine w) v hv)

end
end Bridge.Forward.Within
