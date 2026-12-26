import Bridge.CapSides

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

def sitesOK (j v : Nat) : Bool :=
  let w := fpPt (SectionJ.Labels.labelAt (F0 j) (⟨v%3,Nat.mod_lt _ (by decide)⟩))
  let a := limit 0
  let b := limit 1
  let c := limit 3
  decide (n1 w ≤ 4 ∧ radius 1800 < orient b a w ∧
    radius 1800 < orient b c w ∧ radius 1800 < orient c a w)

private theorem table :
    boundaryWitnesses.all (fun r => !(r.1 == 4) || sitesOK r.2.1 r.2.2.2) = true := by
  set_option maxHeartbeats 4500000 in
    decide +kernel

theorem below {j : Nat} (h : hasBoundary 4 j 0 = true) :
    ∃ v, sitesOK j v = true := by
  obtain ⟨v,_,hit⟩ := List.any_eq_true.mp h
  have e := List.all_eq_true.mp table (4,j,0,v) (List.contains_iff_mem.mp hit)
  exact ⟨v, by simpa using e⟩

end
end Bridge.Forward.Mixed
