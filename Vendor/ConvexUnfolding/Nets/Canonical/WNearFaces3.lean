module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample960 : (List.range' 960 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample976 : (List.range' 976 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample992 : (List.range' 992 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1008 : (List.range' 1008 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1024 : (List.range' 1024 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1040 : (List.range' 1040 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1056 : (List.range' 1056 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1072 : (List.range' 1072 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1088 : (List.range' 1088 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1104 : (List.range' 1104 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1120 : (List.range' 1120 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1136 : (List.range' 1136 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1152 : (List.range' 1152 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1168 : (List.range' 1168 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1184 : (List.range' 1184 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1200 : (List.range' 1200 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1216 : (List.range' 1216 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1232 : (List.range' 1232 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1248 : (List.range' 1248 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1264 : (List.range' 1264 16).all triangleOK=true := by decide +kernel
theorem triangleOKRegion960 (i : Nat) (lo : 960≤i) (hi : i<1280) : triangleOK i=true := by
  have allRows : (List.range' 960 320).all triangleOK=true :=
    (interval_join 960 160 160 (interval_join 960 80 80 (interval_join 960 32 48 (interval_join 960 16 16 sample960 sample976) (interval_join 992 16 32 sample992 (interval_join 1008 16 16 sample1008 sample1024))) (interval_join 1040 32 48 (interval_join 1040 16 16 sample1040 sample1056) (interval_join 1072 16 32 sample1072 (interval_join 1088 16 16 sample1088 sample1104)))) (interval_join 1120 80 80 (interval_join 1120 32 48 (interval_join 1120 16 16 sample1120 sample1136) (interval_join 1152 16 32 sample1152 (interval_join 1168 16 16 sample1168 sample1184))) (interval_join 1200 32 48 (interval_join 1200 16 16 sample1200 sample1216) (interval_join 1232 16 32 sample1232 (interval_join 1248 16 16 sample1248 sample1264)))))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
