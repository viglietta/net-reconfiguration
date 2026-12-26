module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample256 : (List.range' 256 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample260 : (List.range' 260 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample264 : (List.range' 264 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample268 : (List.range' 268 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample272 : (List.range' 272 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample276 : (List.range' 276 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample280 : (List.range' 280 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample284 : (List.range' 284 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample288 : (List.range' 288 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample292 : (List.range' 292 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample296 : (List.range' 296 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample300 : (List.range' 300 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample304 : (List.range' 304 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample308 : (List.range' 308 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample312 : (List.range' 312 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample316 : (List.range' 316 4).all pageOK=true := by decide +kernel
theorem pageOKRegion256 (i : Nat) (lo : 256≤i) (hi : i<320) : pageOK i=true := by
  have allRows : (List.range' 256 64).all pageOK=true :=
    (interval_join 256 32 32 (interval_join 256 16 16 (interval_join 256 8 8 (interval_join 256 4 4 sample256 sample260) (interval_join 264 4 4 sample264 sample268)) (interval_join 272 8 8 (interval_join 272 4 4 sample272 sample276) (interval_join 280 4 4 sample280 sample284))) (interval_join 288 16 16 (interval_join 288 8 8 (interval_join 288 4 4 sample288 sample292) (interval_join 296 4 4 sample296 sample300)) (interval_join 304 8 8 (interval_join 304 4 4 sample304 sample308) (interval_join 312 4 4 sample312 sample316))))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
