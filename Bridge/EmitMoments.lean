import Bridge.EmitSums

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.Hol SectionI.H1Cert
open SingleCut Chain Chain.Cuts ColumnFaces
open Chain.Patch (dart)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 550000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q L H C A k f : Nat} {mask : List Bool}
    (s : Scene I reg p q H C A k f mask)
open SectionI.Ext SectionC.DyadicBounds SectionC.CircuitBounds
open SectionJ.TheoremT.SourcePhase
variable (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf))

private theorem square (r : Rat) : 0 ≤ r*r := by
  by_cases h : 0 ≤ r
  · exact Rat.mul_nonneg h h
  · have k : 0 ≤ -r := by grind only
    have := Rat.mul_nonneg k k
    grind only

private theorem in_box {x y r : Rat} (rp : 0 < r) (h : x*x + y*y ≤ r*r) : Bounded x r := by
  have := square y
  constructor
  · apply Classical.byContradiction
    intro neg
    have := Rat.mul_pos (show 0 < -r-x by grind only) (show 0 < r-x by grind only)
    grind only
  · apply Classical.byContradiction
    intro neg
    have := Rat.mul_pos (show 0 < x-r by grind only) (show 0 < x+r by grind only)
    grind only

private theorem mean (xs : List Nat) (b v : Nat → Rat) (c r : Rat)
    (nz : ∀ i ∈ xs, 0 ≤ b i)
    (near : ∀ i ∈ xs, Bounded (v i - c) r) :
    Bounded (lsum xs (fun i => b i * v i) - lsum xs b * c) (lsum xs b * r) := by
  induction xs with
  | nil => simp [Bounded,lsum]; grind only
  | cons i xs ih =>
    have rest := ih (fun j h => nz j (List.mem_cons_of_mem _ h))
      (fun j h => near j (List.mem_cons_of_mem _ h))
    have hit := nz i List.mem_cons_self
    have l := Rat.mul_le_mul_of_nonneg_left (near i List.mem_cons_self).1 hit
    have u := Rat.mul_le_mul_of_nonneg_left (near i List.mem_cons_self).2 hit
    unfold Bounded at *
    rw [lsum_cons,lsum_cons]
    grind only

def centerPoint : Q2 := (1/2,SectionC.SourcePlacement.centerY)

theorem moment_at (fine : Precision I.problem p q L) (c : Nat) :
    Box (sub2 (firstMoment reg a j c p q)
      (scale2 (charged reg a j c p q) centerPoint)) (error I.problem L/8) := by
  let S := component reg a j c
  let w := charge I.problem p q
  let P := position I.problem p q
  have points (v : Nat) (hv : v ∈ S) :
      0 ≤ w v ∧ Box (sub2 (P v) centerPoint) (radius q) := by
    obtain ⟨⟨x,m,rfl⟩,_⟩ := (component_mem reg a j c _).mp hv
    unfold w P position
    rw [charge_at m rfl,Patch.decode,Patch.projection _ fine _ m]
    have dist := distance I.problem fine x
    refine ⟨Rat.le_of_lt (pointwise _ fine.two fine.fine (by have := fine.scale; omega) x m).1,
      in_box (radius_pos q) dist, in_box (y := (pos I.problem p x).1 - 1/2) (radius_pos q) ?_⟩
    rw [Rat.add_comm]
    exact dist
  have l := mean S w (fun i => (P i).1) centerPoint.1 (radius q)
    (fun i h => (points _ h).1) (fun i h => (points _ h).2.1)
  have u := mean S w (fun i => (P i).2) centerPoint.2 (radius q)
    (fun i h => (points _ h).1) (fun i h => (points _ h).2.2)
  have t : lsum S w ≤ 3 * radius 600 := (limits reg a j fine c).2.2
  have b := Rat.mul_le_mul_of_nonneg_right t (radius_nonneg q)
  have := Rat.mul_nonneg (radius_nonneg q) (radius_nonneg 600)
  have := (accumulated I.problem fine).1
  have budget : lsum S w * radius q ≤ error I.problem L/8 := by grind only
  have big {x : Rat} (h : Bounded x (lsum S w * radius q)) : Bounded x (error I.problem L/8) :=
    by unfold Bounded at *; grind only
  exact ⟨big l,big u⟩

theorem combined_moment (fine : Precision I.problem p q L) :
    let v := firstMoment reg a j 0 p q
    let w := firstMoment reg a j 1 p q
    let b := charged reg a j 0 p q
    let d := charged reg a j 1 p q
    Box (sub2 (add2 v w) (scale2 (b+d) centerPoint)) (error I.problem L/4) := by
  have h := box_add _ _ _ _ (moment_at reg a j fine 0) (moment_at reg a j fine 1)
  dsimp only
  unfold Box Bounded sub2 scale2 add2 at *
  grind only

end
end Bridge.Forward.Fan
