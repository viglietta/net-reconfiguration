import Bridge.FirstMoment

namespace Bridge.Chain
open ConvexUnfolding SingleCut Plan Padded
open SectionC SectionC.SourcePlacement SectionC.DyadicBounds
open SectionI SectionI.ReliefSelection
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 550000
variable {ι : Type} (d : Problem ι) {p q L : Nat}
open PropW.Rows (csC)

def firstRise (r k : Rat) := (1-centerY/rootY)*((1-r)*k)

theorem first_value (p q : Nat) :
    (Patch.point d p q .first).z = firstRise (radius q) (c p (provisional d p)) := by
  classical
  let vs := (Sequence.middle d ++ [Vertex.last]).filter (onColumn d)
  have eq : column d = Vertex.first :: vs := by rfl
  have idx : index d .first = 0 := by simp [index,eq]
  change (Patch.source d p q .first).2 = _
  rw [Patch.source,Patch.window,idx,List.drop_zero,Patch.line,samples,provisional,eq,List.map_cons,grid,draw]
  simp only [List.drop_succ_cons,List.drop_zero,List.headD_cons,lift,Patch.scale,firstRise,
    Rat.mul_zero,Rat.zero_add]

theorem first_identity (r k : Rat) :
    firstRise r k * firstRise r k / csC * centerY = (1-r)*(1-r)*(2*k*k) := by
  have h : (1-centerY/rootY)*(1-centerY/rootY)*centerY = 2*csC := by decide +kernel
  have pos : 0 < csC := by decide +kernel
  have e : firstRise r k * firstRise r k / csC * csC = firstRise r k * firstRise r k :=
    Rat.div_mul_cancel (Rat.ne_of_gt pos)
  apply Rat.le_antisymm
  all_goals
    apply Rat.le_of_mul_le_mul_right _ pos
    have j := congrArg (fun x => x * centerY) e
    have u := congrArg (fun x => x * ((1-r)*(1-r)*k*k)) h
    unfold firstRise at *
    grind only

private theorem compression {m r : Rat} (a : 0 ≤ m) (b : m ≤ 2)
    (p : 0 ≤ r) (u : r ≤ 1) :
    m - 4*r ≤ (1-r)*(1-r)*m ∧ (1-r)*(1-r)*m ≤ m := by
  have sq := Rat.mul_nonneg p p
  have hi := Rat.mul_le_mul_of_nonneg_left u p
  have h := Rat.mul_le_mul_of_nonneg_right (show 1-2*r ≤ (1-r)*(1-r) by grind only) a
  have t := Rat.mul_le_mul_of_nonneg_right (show (1-r)*(1-r) ≤ 1 by grind only) a
  have := Rat.mul_le_mul_of_nonneg_left b p
  grind only

theorem first_window (fine : Precision d p q L) (big : 2*count d+2000 ≤ L) :
    let v := (Patch.point d p q .first).z
    0 < v ∧ PropW.WWindow (T d) (v*v/csC) := by
  rw [first_value]
  let r := radius q
  let k := c p (provisional d p)
  let v := firstRise r k
  let W := v*v/csC
  obtain ⟨kn,lo,hi⟩ := first_round d fine big
  change 0 ≤ k at kn
  change 0 ≤ centerY*(3*radius 600)-2*k*k at lo
  change centerY*(3*radius 600)-2*k*k ≤ 7*r at hi
  have small : 10000000*r ≤ centerY*unit d := (first_precision d fine big).1
  have non := radius_nonneg q
  have cap := radius_le_one q
  have n : 0 ≤ 2*k*k := Rat.mul_nonneg (Rat.mul_nonneg (by decide) kn) kn
  have c2 : centerY*(3*radius 600) ≤ 2 := by decide +kernel
  have bound := compression n (by grind only) non cap
  have id : W * centerY = (1-r)*(1-r)*(2*k*k) := first_identity r k
  have w : 0 < centerY := fixed_center_bounds.1
  have ew : eta (T d) = unit d/64 := by
    unfold eta unit
    change radius 600 / (64 * (T d:Rat)) = _
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind only
  have low : 3*nu-(256/1000000)*eta (T d) ≤ W := by
    apply Rat.le_of_mul_le_mul_right _ w
    rw [ew]
    change (3*radius 600-(256/1000000)*(unit d/64))*centerY ≤ W*centerY
    unfold r at *
    grind only
  have high : W ≤ 3*nu := by
    apply Rat.le_of_mul_le_mul_right _ w
    change W*centerY ≤ 3*radius 600*centerY
    unfold r at *
    grind only
  refine ⟨?_,low,high⟩
  have smallU : unit d ≤ radius 600 := by
    have t : (1:Rat) ≤ (T d:Rat) := by exact_mod_cast (show 1 ≤ T d from LoadScale.positive _ _ _)
    have := Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt (unit_pos d))
    rw [unit_T] at this
    grind only
  have WP : 0 < W := by
    rw [ew] at low
    change 3*radius 600-(256/1000000)*(unit d/64) ≤ W at low
    have := radius_pos 600
    grind only
  have vn : 0 ≤ v := Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 1-centerY/rootY)
    (Rat.mul_nonneg (show 0 ≤ 1-r by unfold r; grind only) kn)
  change 0 < v
  by_cases e : v = 0
  · simp [W,e,Rat.div_def] at WP
  · grind only

end
end Bridge.Chain
