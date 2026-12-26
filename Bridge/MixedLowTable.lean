import Bridge.MixedBarrier

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
open Fan Fan.Root Chain Chain.Cuts.FanPath
open CanonicalTreeUnfolding ConnectedDevelopment SectionI.Strong
open GuardErrors MeshGlue

def sideY (c : Nat) (E : Point Rat) : Rat := if c=0 then E.2 else -E.2

def witness (c : Nat) (w : Point Rat) : Prop :=
  let x := if c=0 then w.1 else 1-w.1
  1/16 ≤ x ∧ x ≤ 1/2 ∧ 1/4 ≤ -w.2 ∧ -w.2 ≤ 2/3

def fallAxis (c : Nat) : Point Rat :=
  if c=0 then (1,centerY) else (1,-centerY)

def lowOK (c j : Nat) : Prop :=
  (∃ r : Fin 3, extName j r = c) ∧
  (∀ r : Fin 3, extName j r = c → outerStrict (fallAxis c) c j r) ∧
  (j ≠ 140 → (∀ r : Fin 3, extName j r < 3 → extName j r = c) ∧
    ∃ r : Fin 3, witness c (fpPt (extName j r)))

instance lowDec (c j : Nat) : Decidable (lowOK c j) := by
  unfold lowOK outerStrict witness
  infer_instance

def lowerList (c : Nat) : List Nat :=
  if c=0 then [0,1,2,3,4,5,6,7,140] else [140,144,145,146,147,148,149,150,151]

private theorem checked :
    ∀ c : Fin 2, (lowerList c.val).all (fun j => decide (lowOK c.val j)) = true := by
  decide +kernel

theorem low_table {c j : Nat} (h : Lower c j) : lowOK c j := by
  have hc : c < 2 := by unfold Lower at h; omega
  have inside : j ∈ lowerList c := by
    rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [lowerList] <;> omega
  exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨c,hc⟩) _ inside)

theorem fall_clear {c : Nat} (hc : c < 2) :
    Slope true (fallAxis c) ∧
    radius 1854 ≤ PropW.side (fallAxis c) (limit c) (limit 2) ∧
    radius 1854 ≤ PropW.side (fallAxis c) (limit c) (1/2,centerY) := by
  rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> unfold Slope <;> decide +kernel

theorem lower_source {c : Nat} {fs : List Bool} {u : Face} {E : Point Rat}
    (hc : c < 2) (h : Across c u ∨ u = cap fs c)
    (one : radius 1854 ≤ PropW.side E (limit c) (limit 2))
    (two : radius 1854 ≤ PropW.side E (limit c) (1/2,centerY)) : sourceStrict E c u := by
  intro v m ne
  by_cases top : v = 2
  · exact top ▸ one
  have large : 3 ≤ v := by
    rcases h with x|rfl
    · by_cases small : v < 3
      · exact False.elim (ne (x v m small))
      omega
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;>
      simp [onFace,cap,Bridge.Column.corner] at m <;> omega
  rw [centre large]
  exact two

end
end Bridge.Forward.Mixed
