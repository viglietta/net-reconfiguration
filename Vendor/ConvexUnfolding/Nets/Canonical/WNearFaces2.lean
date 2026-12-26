module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample640 : (List.range' 640 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample656 : (List.range' 656 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample672 : (List.range' 672 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample688 : (List.range' 688 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample704 : (List.range' 704 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample720 : (List.range' 720 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample736 : (List.range' 736 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample752 : (List.range' 752 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample768 : (List.range' 768 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample784 : (List.range' 784 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample800 : (List.range' 800 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample816 : (List.range' 816 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample832 : (List.range' 832 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample848 : (List.range' 848 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample864 : (List.range' 864 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample880 : (List.range' 880 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample896 : (List.range' 896 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample912 : (List.range' 912 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample928 : (List.range' 928 16).all triangleOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample944 : (List.range' 944 16).all triangleOK=true := by decide +kernel
theorem triangleOKRegion640 (i : Nat) (lo : 640≤i) (hi : i<960) : triangleOK i=true := by
  have allRows : (List.range' 640 320).all triangleOK=true :=
    (interval_join 640 160 160 (interval_join 640 80 80 (interval_join 640 32 48 (interval_join 640 16 16 sample640 sample656) (interval_join 672 16 32 sample672 (interval_join 688 16 16 sample688 sample704))) (interval_join 720 32 48 (interval_join 720 16 16 sample720 sample736) (interval_join 752 16 32 sample752 (interval_join 768 16 16 sample768 sample784)))) (interval_join 800 80 80 (interval_join 800 32 48 (interval_join 800 16 16 sample800 sample816) (interval_join 832 16 32 sample832 (interval_join 848 16 16 sample848 sample864))) (interval_join 880 32 48 (interval_join 880 16 16 sample880 sample896) (interval_join 912 16 32 sample912 (interval_join 928 16 16 sample928 sample944)))))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
