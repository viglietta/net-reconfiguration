module
public import ConvexUnfolding.Nets.Canonical.WNearTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Local incidence and point data for the canonical A sweep
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.NearGeometry
set_option maxRecDepth 20000 in
private theorem sample128 : (List.range' 128 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample132 : (List.range' 132 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample136 : (List.range' 136 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample140 : (List.range' 140 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample144 : (List.range' 144 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample148 : (List.range' 148 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample152 : (List.range' 152 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample156 : (List.range' 156 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample160 : (List.range' 160 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample164 : (List.range' 164 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample168 : (List.range' 168 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample172 : (List.range' 172 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample176 : (List.range' 176 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample180 : (List.range' 180 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample184 : (List.range' 184 4).all pageOK=true := by decide +kernel
set_option maxRecDepth 20000 in
private theorem sample188 : (List.range' 188 4).all pageOK=true := by decide +kernel
theorem pageOKRegion128 (i : Nat) (lo : 128≤i) (hi : i<192) : pageOK i=true := by
  have allRows : (List.range' 128 64).all pageOK=true :=
    (interval_join 128 32 32 (interval_join 128 16 16 (interval_join 128 8 8 (interval_join 128 4 4 sample128 sample132) (interval_join 136 4 4 sample136 sample140)) (interval_join 144 8 8 (interval_join 144 4 4 sample144 sample148) (interval_join 152 4 4 sample152 sample156))) (interval_join 160 16 16 (interval_join 160 8 8 (interval_join 160 4 4 sample160 sample164) (interval_join 168 4 4 sample168 sample172)) (interval_join 176 8 8 (interval_join 176 4 4 sample176 sample180) (interval_join 184 4 4 sample184 sample188))))
  exact List.all_eq_true.mp allRows i (List.mem_range'_1.mpr ⟨lo,hi⟩)
end ConvexUnfolding.SectionJ.Canonical.NearGeometry
