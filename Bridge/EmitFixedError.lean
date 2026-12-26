import Bridge.GuardBox
import Bridge.HeightRemainder

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward
open ConvexUnfolding SectionI SectionI.Ext SectionI.PropW SectionI.ReliefSelection
open SectionJ.Canonical SectionJ.Registered SectionC.DyadicBounds
open SectionH.FixedSupport SectionH.FixedSupport.Cert
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 15000

theorem table_error (N J T H v : Nat) (hj : 1 ≤ J) (le : J ≤ T) (hv : v < 901)
    (t : Nat → Rat) (ht : ∀ j, j < 4 → t j = FixedReference.slot J T j) :
    (FixedReference.shape N J T H v).z.abs ≤ 4 ∧
    ((FixedReference.shape N J T H v).z - recordBaseHeight glob (heightRecord v) t).abs ≤
      Perturb.heightError N T := by
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := FixedReference.fixed N J T H hj le
  rw [eq v hv]
  obtain ⟨hm,ok⟩ := FixedReference.record H v hv
  refine ⟨(GuardBox.record_box N J T v hj le _ _ hm ok).2.2,?_⟩
  let d := FixedReference.delta H v
  let s := ((1/(T:Rat))/power 768)*reliefEpsilon N T
  have hdm := vtab_dm_le _ _ hm
  have hdm' : ((heightRecord v).dm:Rat) ≤ 7*(glob.dD:Rat) := by exact_mod_cast hdm
  have hd7 : d ≤ 7 := Rat.le_of_mul_le_mul_right (Rat.le_trans ok.2 hdm')
    (show (0:Rat)<(glob.dD:Rat) by decide +kernel)
  have df := recordHeight_perturb glob (heightRecord v) t (reliefEpsilon N T) d
  rw [ht 0 (by decide),ht 1 (by decide),ht 2 (by decide),ht 3 (by decide)] at df
  have same : (FixedReference.point N J T H v).z =
      recordBaseHeight glob (heightRecord v) t + s*d := df
  have nonneg : 0 ≤ s := Rat.mul_nonneg (Perturb.upper_factor_unit T (Nat.le_trans hj le)).1
    (reliefEpsilon_bounds N T (Nat.le_trans hj le)).1
  have b : 0 ≤ s*d := Rat.mul_nonneg nonneg ok.1
  have up := Rat.mul_le_mul_of_nonneg_left hd7 nonneg
  have reserve : Perturb.heightError N T = 7*s := by unfold Perturb.heightError s; grind only
  rw [same,reserve,Rat.abs_of_nonneg (by grind only)]
  grind only

theorem fixed_error {n : Nat} (I : Instance n) (H v : Nat) (hv : v < 901)
    (t : Nat → Rat)
    (ht : ∀ j, j < 4 → t j = FixedReference.slot (FixedReference.J I) (Padded.T I.problem) j) :
    (fixedHeights (Padded.count I.problem) H I v).abs ≤ 4 ∧
    (fixedHeights (Padded.count I.problem) H I v - recordBaseHeight glob (heightRecord v) t).abs ≤
      Perturb.heightError (Padded.count I.problem) (Padded.T I.problem) := by
  have hj : 1 ≤ FixedReference.J I := LoadScale.J_positive _ _ _
  have le : FixedReference.J I ≤ Padded.T I.problem := by
    rw [FixedReference.split I]
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact table_error _ _ _ _ _ hj le hv t ht

end
end Bridge.Forward
