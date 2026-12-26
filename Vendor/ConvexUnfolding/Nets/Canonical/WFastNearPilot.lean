module
public import ConvexUnfolding.Nets.Canonical.WFastSweepFast
public import ConvexUnfolding.Nets.Canonical.WSweepBoxSound
public import ConvexUnfolding.Nets.Canonical.WNearGeometry
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Combined fixed sweep proof for the first eight ranks of the 1280 block. -/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.IdentCore
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem fastSweepBand (lo n : Nat) (hb : lo+n≤1750)
    (h : (List.range' lo n).all (fun i => wOrdered fcA FastSweep.sweep 1750 i &&
      SweepBox.row NearGeometry.near i)=true) :
    (List.range' lo n).all (fun i => wOrdered fcA FastSweep.sweep 1750 i &&
      wNearRow fcA FastSweep.sweep coreA 21839 i)=true :=
  SweepBox.band_sound NearGeometry.near NearGeometry.near_eq lo n hb h

theorem fastRanks1280 : (List.range' 1280 8).all (fun i => wOrdered fcA FastSweep.sweep 1750 i &&
    wNearRow fcA FastSweep.sweep coreA 21839 i)=true := by
  apply fastSweepBand 1280 8 (by decide)
  rw [← FastSweep.sweepF_eq]; decide +kernel

#print axioms fastRanks1280
end ConvexUnfolding.SectionJ.Canonical
