module
public import ConvexUnfolding.Nets.Canonical.WPureJointData

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

A slot lookup assigning velocities to common names has zero pure row
outside the finite list of exceptional patterns.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys
open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep

noncomputable section

def entries {α : Type} (A : List (List α)) (d : α) (i : Nat) := (A.getD (i/32) []).getD (i%32) d

def matchIndices (orig : List (List Tri3)) (proj : List (List Nat)) (h : Nat) :=
  (List.range 3).all fun k => decide (idAt orig h k=entries proj 0 (jointKey h k))

theorem from_joint_slot (slot : Nat) (U : Nat → Nat → Point Rat) (values : List (List (Point Rat)))
    (orig : List (List Tri3)) (proj : List (List Nat))
    (val : ∀ h k, U h k=entries values (0,0) (idAt orig h k))
    (hmatch : ∀ h, h<1750 → matchIndices orig proj h=true)
    (hz : entries values (0,0) (entries proj 0 0)=(0,0))
    (z : slotTest slot 0 (loPure slot)=true)
    (others : exceptions.all (fun c => boundedRowTest fcA U 1750 slot c (loPure slot))=true)
    (j : Nat) (h : jointChunk j=true) : (rpA.getD j []).all (fun c => boundedRowTest fcA U 1750 slot c (loPure slot))=true := by
  apply List.all_eq_true.mpr
  intro c hc
  have cert := List.all_eq_true.mp h c hc
  simp only [jointTest,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at cert
  rcases cert with ⟨⟨ha,hb⟩,hne|he⟩
  · let field := fun a => entries values (0,0) (entries proj 0 a)
    have name (f k : Nat) (hf : f<1750) (hk : k<3) : U f k=field (jointKey f k) := by
      have vv := List.all_eq_true.mp (hmatch f hf) k (List.mem_range.mpr hk)
      have vv' : idAt orig f k=entries proj 0 (jointKey f k) := _root_.of_decide_eq_true vv
      rw [val,vv']
    have eq := rowC_congr_bounded fcA U (fun f k => field (jointKey f k)) 1750 c ha hb name
    rw [neutral_row_eq jointKey c field hz hne] at eq
    simp only [boundedRowTest,decide_eq_true ha,decide_eq_true hb,Bool.true_and,eq,z]
  · exact List.all_eq_true.mp others c (List.contains_iff_mem.mp he)
#print axioms from_joint_slot
end
end ConvexUnfolding.SectionJ.Canonical.PureKeys
