module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample192 : (List.range' 192 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample196 : (List.range' 196 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample200 : (List.range' 200 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample204 : (List.range' 204 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample208 : (List.range' 208 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample212 : (List.range' 212 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample216 : (List.range' 216 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample220 : (List.range' 220 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample224 : (List.range' 224 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample228 : (List.range' 228 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample232 : (List.range' 232 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample236 : (List.range' 236 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample240 : (List.range' 240 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample244 : (List.range' 244 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample248 : (List.range' 248 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample252 : (List.range' 252 4).all pageOK=true := by decide +kernel
theorem pageOKRegion192 (i : Nat) (lo : 192≤i) (hi : i<256) : pageOK i=true := by
  have allRows : (List.range' 192 64).all pageOK=true :=
    (interval_join 192 32 32 (interval_join 192 16 16 (interval_join 192 8 8 (interval_join 192 4 4 sample192 sample196) (interval_join 200 4 4 sample200 sample204)) (interval_join 208 8 8 (interval_join 208 4 4 sample208 sample212) (interval_join 216 4 4 sample216 sample220))) (interval_join 224 16 16 (interval_join 224 8 8 (interval_join 224 4 4 sample224 sample228) (interval_join 232 4 4 sample232 sample236)) (interval_join 240 8 8 (interval_join 240 4 4 sample240 sample244) (interval_join 248 4 4 sample248 sample252))))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
