import Bridge.WithinFinite
import Bridge.EmitCross
import Bridge.CapSides

namespace Bridge.Forward.Within
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter MaskPermutation
open SectionI SectionI.PropW SectionI.PropW.Rows SectionI.PropW.FlatBind
open SectionI.PropW.FlatSep SectionJ.Canonical
open SectionH.CountingExterior.ExteriorMesh

open SectionI.PropW.IdentCore SectionI.Interface
open SingleCut SectionJ.TheoremT.SourcePhase
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

open Chain
open Chain.Cuts hiding Table
open RationalTreeDevelopment SectionI.Fib
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    {p q H C A k f : Nat} {mask : List Bool}

open ConnectedDevelopment CanonicalTreeUnfolding
open SectionH.CountingExterior.ExteriorDecode

open SectionJ.Development
variable {reg} (w : Table) (z : Scene I reg p q H C A k f mask)
    {L : Nat} (fine : Precision I.problem p q L) (l : Live reg mask)

open SectionI.Strong
variable (space : 2*Padded.count I.problem+3500 ≤ f)
    (tA : Certificate leftTable I p q H) (tB : Certificate rightTable I p q H)
include fine l space

theorem location (t : Certificate w I p q H)
    (u v : Nat) (hu : ∃ g, g < w.n ∧ w.loc g = u)
    (hv : ∃ g, g < w.n ∧ w.loc g = v) (ne : u ≠ v)
    (e : PairClasses.Unglued M mask (face reg u) (face reg v)) :
    Drawing.Apart (z.actual (face reg u)) (z.actual (face reg v)) := by
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  exact finite w z fine l space t a b ha hb (fun h => ne (congrArg w.loc h)) e

include tA
include tB in
theorem same : z.Same := by
  intro i j hi hj ne sides edge
  rw [← exterior reg i,← exterior reg j] at edge ⊢
  cases h : CanB.bList.contains i with
  | false =>
    exact location leftTable z fine l space tA _ _
      (coverA i hi h) (coverA j hj (sides.symm.trans h)) (by omega) edge
  | true =>
    exact location rightTable z fine l space tB _ _
      (coverB i hi h) (coverB j hj (sides.symm.trans h)) (by omega) edge

theorem upper_caps : Mixed.ACap z := by
  intro a ha j hj side split
  have at_cap : ∃ g, g < leftTable.n ∧ leftTable.loc g = a := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
    · exact ⟨1748,by change 1748 < 1750; decide,by change locA 1748 = 0; decide +kernel⟩
    · exact ⟨1749,by change 1749 < 1750; decide,by change locA 1749 = 1; decide +kernel⟩
  have feq : Mixed.faceNo D (Mixed.cap (Sequence.flags I.problem) a) = face reg a := by
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> rfl
  unfold Mixed.Paid
  unfold Mixed.Split at split
  rw [feq,← exterior reg j] at split ⊢
  exact location leftTable z fine l space tA _ _ at_cap (coverA j hj side) (by omega) split

end
end Bridge.Forward.Within
