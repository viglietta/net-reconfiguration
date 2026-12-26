module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample0 : (List.range' 0 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample4 : (List.range' 4 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample8 : (List.range' 8 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample12 : (List.range' 12 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample16 : (List.range' 16 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample20 : (List.range' 20 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample24 : (List.range' 24 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample28 : (List.range' 28 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample32 : (List.range' 32 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample36 : (List.range' 36 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample40 : (List.range' 40 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample44 : (List.range' 44 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample48 : (List.range' 48 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample52 : (List.range' 52 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample56 : (List.range' 56 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample60 : (List.range' 60 4).all pageOK=true := by decide +kernel
theorem pageOKRegion0 (i : Nat) (lo : 0≤i) (hi : i<64) : pageOK i=true := by
  have allRows : (List.range' 0 64).all pageOK=true :=
    (interval_join 0 32 32 (interval_join 0 16 16 (interval_join 0 8 8 (interval_join 0 4 4 sample0 sample4) (interval_join 8 4 4 sample8 sample12)) (interval_join 16 8 8 (interval_join 16 4 4 sample16 sample20) (interval_join 24 4 4 sample24 sample28))) (interval_join 32 16 16 (interval_join 32 8 8 (interval_join 32 4 4 sample32 sample36) (interval_join 40 4 4 sample40 sample44)) (interval_join 48 8 8 (interval_join 48 4 4 sample48 sample52) (interval_join 56 4 4 sample56 sample60))))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
