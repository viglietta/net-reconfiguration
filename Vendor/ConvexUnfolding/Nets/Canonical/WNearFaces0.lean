module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample0 : (List.range' 0 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample16 : (List.range' 16 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample32 : (List.range' 32 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample48 : (List.range' 48 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample64 : (List.range' 64 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample80 : (List.range' 80 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample96 : (List.range' 96 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample112 : (List.range' 112 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample128 : (List.range' 128 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample144 : (List.range' 144 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample160 : (List.range' 160 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample176 : (List.range' 176 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample192 : (List.range' 192 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample208 : (List.range' 208 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample224 : (List.range' 224 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample240 : (List.range' 240 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample256 : (List.range' 256 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample272 : (List.range' 272 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample288 : (List.range' 288 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample304 : (List.range' 304 16).all triangleOK=true := by decide +kernel
theorem triangleOKRegion0 (i : Nat) (lo : 0≤i) (hi : i<320) : triangleOK i=true := by
  have allRows : (List.range' 0 320).all triangleOK=true :=
    (interval_join 0 160 160 (interval_join 0 80 80 (interval_join 0 32 48 (interval_join 0 16 16 sample0 sample16) (interval_join 32 16 32 sample32 (interval_join 48 16 16 sample48 sample64))) (interval_join 80 32 48 (interval_join 80 16 16 sample80 sample96) (interval_join 112 16 32 sample112 (interval_join 128 16 16 sample128 sample144)))) (interval_join 160 80 80 (interval_join 160 32 48 (interval_join 160 16 16 sample160 sample176) (interval_join 192 16 32 sample192 (interval_join 208 16 16 sample208 sample224))) (interval_join 240 32 48 (interval_join 240 16 16 sample240 sample256) (interval_join 272 16 32 sample272 (interval_join 288 16 16 sample288 sample304)))))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
