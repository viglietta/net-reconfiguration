module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample1600 : (List.range' 1600 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1616 : (List.range' 1616 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1632 : (List.range' 1632 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1648 : (List.range' 1648 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1664 : (List.range' 1664 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1680 : (List.range' 1680 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1696 : (List.range' 1696 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1712 : (List.range' 1712 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1728 : (List.range' 1728 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample1744 : (List.range' 1744 6).all triangleOK=true := by decide +kernel
theorem triangleOKRegion1600 (i : Nat) (lo : 1600≤i) (hi : i<1750) : triangleOK i=true := by
  have allRows : (List.range' 1600 150).all triangleOK=true :=
    (interval_join 1600 80 70 (interval_join 1600 32 48 (interval_join 1600 16 16 sample1600 sample1616) (interval_join 1632 16 32 sample1632 (interval_join 1648 16 16 sample1648 sample1664))) (interval_join 1680 32 38 (interval_join 1680 16 16 sample1680 sample1696) (interval_join 1712 16 22 sample1712 (interval_join 1728 16 6 sample1728 sample1744))))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
