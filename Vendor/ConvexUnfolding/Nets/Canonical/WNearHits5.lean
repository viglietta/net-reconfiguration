module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample320 : (List.range' 320 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample324 : (List.range' 324 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample328 : (List.range' 328 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample332 : (List.range' 332 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample336 : (List.range' 336 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample340 : (List.range' 340 2).all pageOK=true := by decide +kernel
theorem pageOKRegion320 (i : Nat) (lo : 320≤i) (hi : i<342) : pageOK i=true := by
  have allRows : (List.range' 320 22).all pageOK=true :=
    (interval_join 320 12 10 (interval_join 320 4 8 sample320 (interval_join 324 4 4 sample324 sample328)) (interval_join 332 4 6 sample332 (interval_join 336 4 2 sample336 sample340)))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
