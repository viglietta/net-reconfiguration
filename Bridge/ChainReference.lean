import Bridge.ChainAligned

namespace Bridge.Chain.Cuts
open ConvexUnfolding SectionI.Con.RefSem SectionI.Fib SectionC
open FixedGuardData SingleCut
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {n : Nat}

def fixedHeights (N H : Nat) (I : Instance n) (v : Nat) : Rat :=
  (FixedReference.shape N (FixedReference.J I) (Padded.T I.problem) H v).z

theorem anchor_zero (r : Nat → Rat) (v : Nat) (h : v < 3) : (fixedPt r v).z = 0 := by
  have mem : v ∈ macroVertices := by simp only [macroVertices,List.mem_cons]; omega
  have fresh : v ∉ plan.map (fun x => x.address.vertex) :=
    fun e => (List.nodup_append.mp fixed_vertex_labels_fresh).2.2 _ mem _ e rfl
  rw [fixedPt,ptRun_outside _ _ _ _ _ _ fresh]
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hv with rfl|rfl|rfl <;> decide +kernel

theorem reference (p q N H : Nat) (I : Instance n) :
    GuardTransfer.Reference (Sequence.flags I.problem) N H I
      (points I.problem p q (fixedHeights N H I)) := by
  let d := I.problem
  let h := fixedHeights N H I
  let t : Table := ⟨footprint d h,fun _ => [],fun _ _ => 0, fun _ _ => (0,0)⟩
  intro u _
  refine ⟨fixed_projection d p q t h u,?_⟩
  change (points d p q h (fixed d u)).z = h u
  rw [points,Patch.positions,fixed_value]
  by_cases a : u < 3
  · rw [ite_eq_left a,ite_eq_left (by omega : u < 3+Padded.count d)]
    have z : h u = 0 := anchor_zero _ _ a
    rw [z]
    have hu : u = 0 ∨ u = 1 ∨ u = 2 := by omega
    rcases hu with rfl|rfl|rfl
    · rw [Patch.left]; rfl
    · rw [Patch.right]; rfl
    · rfl
  · rw [ite_eq_right a,ite_eq_right (by omega : ¬ u+Padded.count d < 3+Padded.count d)]
    simp only [footprint,Nat.add_sub_cancel]

end
end Bridge.Chain.Cuts
