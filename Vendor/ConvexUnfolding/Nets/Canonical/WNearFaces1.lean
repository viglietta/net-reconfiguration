module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample320 : (List.range' 320 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample336 : (List.range' 336 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample352 : (List.range' 352 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample368 : (List.range' 368 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample384 : (List.range' 384 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample400 : (List.range' 400 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample416 : (List.range' 416 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample432 : (List.range' 432 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample448 : (List.range' 448 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample464 : (List.range' 464 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample480 : (List.range' 480 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample496 : (List.range' 496 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample512 : (List.range' 512 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample528 : (List.range' 528 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample544 : (List.range' 544 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample560 : (List.range' 560 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample576 : (List.range' 576 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample592 : (List.range' 592 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample608 : (List.range' 608 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample624 : (List.range' 624 16).all triangleOK=true := by decide +kernel
theorem triangleOKRegion320 (i : Nat) (lo : 320≤i) (hi : i<640) : triangleOK i=true := by
  have allRows : (List.range' 320 320).all triangleOK=true :=
    (interval_join 320 160 160 (interval_join 320 80 80 (interval_join 320 32 48 (interval_join 320 16 16 sample320 sample336) (interval_join 352 16 32 sample352 (interval_join 368 16 16 sample368 sample384))) (interval_join 400 32 48 (interval_join 400 16 16 sample400 sample416) (interval_join 432 16 32 sample432 (interval_join 448 16 16 sample448 sample464)))) (interval_join 480 80 80 (interval_join 480 32 48 (interval_join 480 16 16 sample480 sample496) (interval_join 512 16 32 sample512 (interval_join 528 16 16 sample528 sample544))) (interval_join 560 32 48 (interval_join 560 16 16 sample560 sample576) (interval_join 592 16 32 sample592 (interval_join 608 16 16 sample608 sample624)))))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
