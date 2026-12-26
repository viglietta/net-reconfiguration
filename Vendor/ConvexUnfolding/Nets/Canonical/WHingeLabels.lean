module

public import ConvexUnfolding.Nets.Canonical.WParameters
public import ConvexUnfolding.Nets.Canonical.WFieldGauge

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact common labels of every actual W hinge after source renumbering
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionC.FixedGuardConstruction

noncomputable section

theorem w_original_label_iff (x : W) (hn : 0<srcN x) (i j : Nat) :
    wOriginalLabel x i=wOriginalLabel x j ↔ labOf i=labOf j := by
  have skip (u : Nat) : sourceShift (srcN x) u≠285 := by
    unfold sourceShift
    split <;> omega
  unfold wOriginalLabel
  by_cases ha : labOf i=901 <;> by_cases hb : labOf j=901
  · rw [if_pos ha,if_pos hb]
    exact ⟨fun _ => ha.trans hb.symm,fun _ => rfl⟩
  · rw [if_pos ha,if_neg hb]
    exact ⟨fun h => False.elim (skip _ h.symm),fun h => False.elim (hb (h.symm.trans ha))⟩
  · rw [if_neg ha,if_pos hb]
    exact ⟨fun h => False.elim (skip _ h),fun h => False.elim (ha (h.trans hb))⟩
  · rw [if_neg ha,if_neg hb]
    exact ⟨fun h => sourceShift_injective _ h,fun h => congrArg _ h⟩

def wLabelledHinge (fc : Nat → Tri3) (s : Step) : Bool :=
  let L := fun g k => labOf (cid fc g k)
  (List.range 3).all fun i => (List.range 3).all fun j =>
    decide ((L (sG s) i=L (sG s) j ↔ i=j) ∧
      (sG s=sF s ∨ (L (sG s) i=L (sF s) j ↔
        (i=sKa s ∧ j=sFa s) ∨ (i=sKb s ∧ j=sFb s))))

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem w_labels_A : stepsA.all (wLabelledHinge fcA)=true := by decide +kernel
theorem w_labels_B : stepsB.all (wLabelledHinge fcB)=true := by decide +kernel

theorem w_shared_hinge_labels (x : W) (hn : 0<srcN x) (fc : Nat → Tri3) (s : Step)
    (hs : wLabelledHinge fc s=true) (h : sG s≠sF s) (i j : Nat) (hi : i<3) (hj : j<3) :
    wOriginalLabel x (cid fc (sG s) i)=wOriginalLabel x (cid fc (sF s) j) ↔
      (i=sKa s ∧ j=sFa s) ∨ (i=sKb s ∧ j=sFb s) := by
  have e := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hs i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
  rw [w_original_label_iff x hn]
  exact e.2.resolve_left h

theorem w_face_labels_injective (x : W) (hn : 0<srcN x) (fc : Nat → Tri3) (s : Step)
    (hs : wLabelledHinge fc s=true) (i j : Nat) (hi : i<3) (hj : j<3) :
    wOriginalLabel x (cid fc (sG s) i)=wOriginalLabel x (cid fc (sG s) j) ↔ i=j := by
  rw [w_original_label_iff x hn]
  exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hs i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))).1

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_shared_hinge_labels
#print axioms ConvexUnfolding.SectionJ.Canonical.w_face_labels_injective
