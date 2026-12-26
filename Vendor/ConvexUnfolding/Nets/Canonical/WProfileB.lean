module

public import ConvexUnfolding.Nets.Canonical.WActualRowTransfer
public import ConvexUnfolding.Nets.Canonical.WCoreBData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Positive margin of each packed or virtual row referenced by the W profiles
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def wChunkShape (cs : List (List Nat)) (n last : Nat) : Bool :=
  decide (cs.length=n+1 ∧ (cs.getD n []).length=last) &&
    (List.range n).all (fun i => decide ((cs.getD i []).length=64))

private theorem w_chunk_b : wChunkShape rpB 6 9=true := by decide +kernel

theorem w_chunk_member (cs : List (List Nat)) (n last i : Nat) (hl : last≤64)
    (hs : wChunkShape cs n last=true) (hi : i<64*n+last) : ∃ b∈cs, lk 0 cs i∈b := by
  simp only [wChunkShape,Bool.and_eq_true,decide_eq_true_eq] at hs
  have h0 : i/64<n+1 := by omega
  let b := cs.getD (i/64) []
  refine ⟨b,CanB.getD_mem' _ _ _ (by omega),CanB.getD_mem' _ _ _ ?_⟩
  by_cases h : i/64<n
  · have hb := of_decide_eq_true (List.all_eq_true.mp hs.2 _ (List.mem_range.mpr h))
    dsimp only [b]
    rw [hb]
    exact Nat.mod_lt _ (by decide)
  · have he : i/64=n := by omega
    dsimp only [b]
    rw [he,hs.1.2]
    omega

theorem w_profile_row_b (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) (hi : i<393) :
    rowMargin (srcT x)/2<rowC fcB (fieldAt fcB stepsB (wSelectedHeight x o)) (wCoreRowB i) := by
  obtain ⟨b,hb,hc⟩ := w_chunk_member rpB 6 9 i (by decide) w_chunk_b hi
  exact w_actual_pure_b H x src hx o hr b hb _ hc


end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_profile_row_b
