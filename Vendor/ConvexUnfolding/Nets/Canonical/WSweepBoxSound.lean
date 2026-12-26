module
public import ConvexUnfolding.Nets.Canonical.WSweepBoxFacts
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
The indexed integer comparisons imply the original fixed sweep test. -/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.SweepBox
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.IdentCore
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def row (near : Nat → Nat → Nat → Bool) (i : Nat) : Bool :=
  let c := code i
  (List.range' (i+1) (cut c-(i+1))).all fun j =>
    let d := code j
    let q := next c (j-i-1)
    if q=0 then decide (top c<bottom d)
    else if q=1 then decide (top d<bottom c)
    else near (face c) (face d) q

theorem row_sound (near : Nat → Nat → Nat → Bool)
    (hn : ∀ a b q, near a b q=wNear fcA coreA 21839 a b q)
    (i : Nat) (hi : i<1750) (h : row near i=true) :
    wNearRow fcA FastSweep.sweep coreA 21839 i=true := by
  have I := facts i hi
  unfold row at h
  dsimp only at h
  rw [I.cutEq] at h
  unfold wNearRow
  apply List.all_eq_true.mpr
  intro j hj
  have inRange := List.mem_range'_1.mp hj
  have cutBound : FastSweep.sweep.cut i≤1750 := I.cutEq ▸ I.cutLe
  have J := facts j (by omega)
  have test := List.all_eq_true.mp h j hj
  dsimp only at test ⊢
  simp only [next_eq i (j-i-1) hi,I.faceEq,J.faceEq,hn] at test
  by_cases z : FastSweep.sweep.next i (j-i-1)=0
  · simp only [z,ite_true,decide_eq_true_eq] at test ⊢
    rw [←I.topEq,←J.bottomEq]
    exact coord_lt _ _ test J.bottomLt
  · by_cases o : FastSweep.sweep.next i (j-i-1)=1
    · simp only [ite_eq_right z,ite_eq_left o,decide_eq_true_eq] at test ⊢
      rw [←J.topEq,←I.bottomEq]
      exact coord_lt _ _ test I.bottomLt
    · simpa only [ite_eq_right z,ite_eq_right o] using test

theorem band_sound (near : Nat → Nat → Nat → Bool)
    (hn : ∀ a b q, near a b q=wNear fcA coreA 21839 a b q)
    (lo n : Nat) (hb : lo+n≤1750)
    (h : (List.range' lo n).all (fun i => wOrdered fcA FastSweep.sweep 1750 i && row near i)=true) :
    (List.range' lo n).all (fun i => wOrdered fcA FastSweep.sweep 1750 i &&
       wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hm := List.mem_range'_1.mp hi
  obtain ⟨hw,hr⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i hi)
  exact Bool.and_eq_true_iff.mpr ⟨hw,row_sound near hn i (by omega) hr⟩

end
end ConvexUnfolding.SectionJ.Canonical.SweepBox
#print axioms ConvexUnfolding.SectionJ.Canonical.SweepBox.row_sound
