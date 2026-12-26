module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample1280 : (List.range' 1280 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1296 : (List.range' 1296 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1312 : (List.range' 1312 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1328 : (List.range' 1328 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1344 : (List.range' 1344 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1360 : (List.range' 1360 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1376 : (List.range' 1376 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1392 : (List.range' 1392 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1408 : (List.range' 1408 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1424 : (List.range' 1424 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1440 : (List.range' 1440 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1456 : (List.range' 1456 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1472 : (List.range' 1472 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1488 : (List.range' 1488 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1504 : (List.range' 1504 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1520 : (List.range' 1520 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1536 : (List.range' 1536 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1552 : (List.range' 1552 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1568 : (List.range' 1568 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1584 : (List.range' 1584 16).all triangleOK=true := by decide +kernel
theorem triangleOKRegion1280 (i : Nat) (lo : 1280≤i) (hi : i<1600) : triangleOK i=true := by
  have allRows : (List.range' 1280 320).all triangleOK=true :=
    (interval_join 1280 160 160 (interval_join 1280 80 80 (interval_join 1280 32 48 (interval_join 1280 16 16 sample1280 sample1296) (interval_join 1312 16 32 sample1312 (interval_join 1328 16 16 sample1328 sample1344))) (interval_join 1360 32 48 (interval_join 1360 16 16 sample1360 sample1376) (interval_join 1392 16 32 sample1392 (interval_join 1408 16 16 sample1408 sample1424)))) (interval_join 1440 80 80 (interval_join 1440 32 48 (interval_join 1440 16 16 sample1440 sample1456) (interval_join 1472 16 32 sample1472 (interval_join 1488 16 16 sample1488 sample1504))) (interval_join 1520 32 48 (interval_join 1520 16 16 sample1520 sample1536) (interval_join 1552 16 32 sample1552 (interval_join 1568 16 16 sample1568 sample1584)))))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
