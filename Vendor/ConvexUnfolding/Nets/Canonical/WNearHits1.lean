module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample64 : (List.range' 64 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample68 : (List.range' 68 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample72 : (List.range' 72 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample76 : (List.range' 76 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample80 : (List.range' 80 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample84 : (List.range' 84 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample88 : (List.range' 88 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample92 : (List.range' 92 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample96 : (List.range' 96 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample100 : (List.range' 100 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample104 : (List.range' 104 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample108 : (List.range' 108 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample112 : (List.range' 112 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample116 : (List.range' 116 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample120 : (List.range' 120 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample124 : (List.range' 124 4).all pageOK=true := by decide +kernel
theorem pageOKRegion64 (i : Nat) (lo : 64≤i) (hi : i<128) : pageOK i=true := by
  have allRows : (List.range' 64 64).all pageOK=true :=
    (interval_join 64 32 32 (interval_join 64 16 16 (interval_join 64 8 8 (interval_join 64 4 4 sample64 sample68) (interval_join 72 4 4 sample72 sample76)) (interval_join 80 8 8 (interval_join 80 4 4 sample80 sample84) (interval_join 88 4 4 sample88 sample92))) (interval_join 96 16 16 (interval_join 96 8 8 (interval_join 96 4 4 sample96 sample100) (interval_join 104 4 4 sample104 sample108)) (interval_join 112 8 8 (interval_join 112 4 4 sample112 sample116) (interval_join 120 4 4 sample120 sample124))))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
