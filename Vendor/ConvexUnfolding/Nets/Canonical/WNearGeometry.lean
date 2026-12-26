module
public import ConvexUnfolding.Nets.Canonical.WNearFaces0
public import ConvexUnfolding.Nets.Canonical.WNearFaces1
public import ConvexUnfolding.Nets.Canonical.WNearFaces2
public import ConvexUnfolding.Nets.Canonical.WNearFaces3
public import ConvexUnfolding.Nets.Canonical.WNearFaces4
public import ConvexUnfolding.Nets.Canonical.WNearFaces5
public import ConvexUnfolding.Nets.Canonical.WNearHits0
public import ConvexUnfolding.Nets.Canonical.WNearHits1
public import ConvexUnfolding.Nets.Canonical.WNearHits2
public import ConvexUnfolding.Nets.Canonical.WNearHits3
public import ConvexUnfolding.Nets.Canonical.WNearHits4
public import ConvexUnfolding.Nets.Canonical.WNearHits5
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
private theorem alltriangleOK (i : Nat) (hi : i<1750) : triangleOK i=true := by
  by_cases h320 : i<320
  · exact triangleOKRegion0 i (by omega) h320
  by_cases h640 : i<640
  · exact triangleOKRegion320 i (by omega) h640
  by_cases h960 : i<960
  · exact triangleOKRegion640 i (by omega) h960
  by_cases h1280 : i<1280
  · exact triangleOKRegion960 i (by omega) h1280
  by_cases h1600 : i<1600
  · exact triangleOKRegion1280 i (by omega) h1600
  exact triangleOKRegion1600 i (by omega) hi
private theorem allpageOK (i : Nat) (hi : i<342) : pageOK i=true := by
  by_cases h64 : i<64
  · exact pageOKRegion0 i (by omega) h64
  by_cases h128 : i<128
  · exact pageOKRegion64 i (by omega) h128
  by_cases h192 : i<192
  · exact pageOKRegion128 i (by omega) h192
  by_cases h256 : i<256
  · exact pageOKRegion192 i (by omega) h256
  by_cases h320 : i<320
  · exact pageOKRegion256 i (by omega) h320
  exact pageOKRegion320 i (by omega) hi
open ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.IdentCore
theorem near_eq (a b q : Nat) : near a b q=wNear fcA coreA 21839 a b q := near_of_checks a b q alltriangleOK allpageOK
#print axioms near_eq
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
