import Bridge.ChainFanSizes

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity RationalArea
open RationalDevelopmentCertificate
open SectionI SectionI.TheoremT SectionI.Val SectionI.PropW SectionI.Fib.CT SectionI.Fib.Hol
open SectionC.DyadicBounds
open GuardErrors SingleCut

noncomputable section
set_option maxHeartbeats 800000
variable {n H C A k p q L i j z : Nat} {D : BinaryTarget.Data} {M : Mesh}
    {mask : List Bool} {V : Nat → Fin 3 → Point Rat}
    {X Lay : Nat → Triangle Rat} {s B : Rat} {Q : Nat → Q3}

theorem sum_bound (l : List Nat) (f : Nat → Rat) {a b : Nat} (len : l.length ≤ a)
    (bound : ∀ i ∈ l, f i ≤ power b) : lsum l f ≤ power (a+b) := by
  have aux (u : List Nat) (uBound : ∀ i ∈ u, f i ≤ power b) :
      lsum u f ≤ (u.length:Rat)*power b := by
    induction u with
    | nil => simp [lsum]
    | cons i u ih =>
      have x := uBound i List.mem_cons_self
      have y := ih (fun j h => uBound j (List.mem_cons_of_mem _ h))
      rw [lsum_cons,List.length_cons,Rat.natCast_add,show ((1:Nat):Rat) = 1 from rfl]
      grind only
  have count : (l.length:Rat) ≤ power a := by
    unfold power
    exact_mod_cast Nat.le_trans len (Nat.le_of_lt Nat.lt_two_pow_self)
  rw [power_add]
  exact Rat.le_trans (aux l bound) (Rat.mul_le_mul_of_nonneg_right count (power_nonneg b))

private theorem divide {m e : Nat} {u v : Rat} (hv : radius e ≤ v)
    (a : u.abs ≤ 80*power m) : (u/v).abs ≤ power (e+m+7) := by
  have pos := Lean.Grind.Preorder.lt_of_lt_of_le (radius_pos e) hv
  have gt := power_nonneg m
  have base := Rat.mul_le_mul_of_nonneg_left hv (power_nonneg (e+m+7))
  have exp : power (e+m+7)*radius e = 128*power m := by
    rw [power_add,power_add,show power 7 = 128 by decide +kernel]
    have := radius_power e
    grind only
  rw [exp] at base
  have lo := neg_abs_le u
  have hi := le_abs u
  apply abs_le_of
  · apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    grind only
  · apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
    grind only

theorem rotation_bound {m : Nat} {a b : Q3} {u v : Point Rat}
    (x : PtBits a C) (y : PtBits b C) (ax : RBox a) (by' : RBox b)
    (hu : n1 u ≤ 5*power m) (hv : n1 v ≤ 5*power m) :
    (det (edge a b) (sub v u) / sq (edge a b)).abs ≤ power (8*C+m+7) := by
  have top : (det (edge a b) (sub v u)).abs ≤ 80*power m := by
    apply Rat.le_trans (det_abs_le _ _)
    have len := (GuardMetric.distance ax by').1
    have bnd := Rat.mul_le_mul_of_nonneg_right len (n1_nonneg (sub v u))
    have := n1_sub_le v u
    grind only
  by_cases h : sq (edge a b) = 0
  · have e := (sq_zero_iff _).mp h
    rw [e]
    have z : det (zero : Point Rat) (sub v u) = 0 := by unfold det zero; grind
    rw [z,Rat.div_def,Rat.zero_mul,Rat.abs_of_nonneg (Rat.le_refl)]
    exact power_nonneg _
  · have pos : 0 < sq (edge a b) := by
      have nonneg (x : Rat) : 0 ≤ x*x := by
        by_cases hx : 0 ≤ x
        · exact Rat.mul_nonneg hx hx
        have n : 0 ≤ -x := by grind only
        have := Rat.mul_nonneg n n
        grind only
      have l := nonneg (edge a b).1
      have r := nonneg (edge a b).2
      unfold sq dot at h ⊢
      grind only
    apply divide _ top
    exact sq2_gap _ _ _ _ _ x.1 y.1 x.2.1 y.2.1 pos

variable (I : Instance n) (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (fine : Precision I.problem p q L)
    (close : Close D (GuardReady.chart I p q H) Q C A k)
    (frame : InFrame I.problem D M mask p q (fixedHeights (Padded.count I.problem) H I)
      X Lay V s B) (bound : B ≤ 5*power (frameBits M C A))

include reg fine close frame bound

theorem rotation_at (hi : i < (BinaryTarget.points D).length)
    (hj : j < (BinaryTarget.points D).length) (hz : z < trF M mask) :
    let t := fan reg mask (fixedHeights (Padded.count I.problem) H I) V
    (rotOf (Holonomy.pos (GuardReady.chart I p q H)) (vel D M mask t) z i j).abs ≤
      power (8*C+frameBits M C A+7) := by
  intro t
  have box (a : Nat) (ha : a < (BinaryTarget.points D).length) :=
    GuardBox.all p q (Padded.count I.problem) H I fine a (GuardReady.length_bound reg a ha)
  have value (a : Nat) : n1 (vel D M mask t z a) ≤ 5*power (frameBits M C A) := by
    unfold vel uOf
    exact Rat.le_trans (frame.bound.speed z hz _) bound
  exact rotation_bound (close.bits i hi) (close.bits j hj) (box i hi) (box j hj) (value i) (value j)

end
end Bridge.Chain.Cuts.FanPath
