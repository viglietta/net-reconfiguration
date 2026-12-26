import Bridge.CapBarrier
import Bridge.MixedBarrier

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
open SectionJ.Canonical SectionJ.Canonical.X1F
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000

def contact (c : Nat) : ContactCode :=
  if c = 0 then
    (140,139,1,[(1,0,0,0,false),(1,0,0,2,true),(1,0,1,0,true),(1,0,1,1,false)])
  else
    (140,141,1,[(0,2,0,0,false),(0,2,0,1,true),(0,2,1,0,false),(0,2,1,1,true)])

def pickRow (c : Nat) : RowCode := if c = 0 then (1,0,1,0,true) else (0,2,1,1,true)
def ray (c : Nat) := smul 2 (contactRow (contact c) (pickRow c)).2.2

theorem leaf_sign {c : Nat} (hc : c < 2) :
    checkedSign (contactCoefficients nominalSlots (contact c) (pickRow c)) = some true := by
  rw [← checkedSignF_eq _ _ (val_coefF (contact c) (pickRow c))]
  rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> decide +kernel

set_option synthInstance.maxSize 4096 in
theorem leaf_ok {c : Nat} (hc : c < 2) :
    contact c ∈ CanB.candFlat ∧ (contact c).2.2.1 ≠ 0 ∧ pickRow c ∈ (contact c).2.2.2 := by
  rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> decide +kernel

theorem leaf_geometry {c : Nat} (hc : c < 2) :
    Slope true (ray c) ∧ radius 1854 ≤ PropW.side (ray c) (limit c) (limit 3) := by
  rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> unfold Slope <;> decide +kernel

end
end Bridge.Forward.Mixed
