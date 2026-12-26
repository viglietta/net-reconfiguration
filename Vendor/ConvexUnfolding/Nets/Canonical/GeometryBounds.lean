module

public import ConvexUnfolding.Nets.Canonical.GeomBounds00
public import ConvexUnfolding.Nets.Canonical.GeomBounds01
public import ConvexUnfolding.Nets.Canonical.GeomBounds02
public import ConvexUnfolding.Nets.Canonical.GeomBounds03
public import ConvexUnfolding.Nets.Canonical.GeomBounds04
public import ConvexUnfolding.Nets.Canonical.GeomBounds05
public import ConvexUnfolding.Nets.Canonical.GeomBounds06
public import ConvexUnfolding.Nets.Canonical.GeomBounds07
public import ConvexUnfolding.Nets.Canonical.GeomBounds08
public import ConvexUnfolding.Nets.Canonical.GeomBounds09
public import ConvexUnfolding.Nets.Canonical.GeomBounds10
public import ConvexUnfolding.Nets.Canonical.GeomBounds11
public import ConvexUnfolding.Nets.Canonical.GeomBounds12
public import ConvexUnfolding.Nets.Canonical.GeomBounds13
public import ConvexUnfolding.Nets.Canonical.GeomBounds14
public import ConvexUnfolding.Nets.Canonical.GeomBounds15
public import ConvexUnfolding.Nets.Canonical.GeomBounds16
public import ConvexUnfolding.Nets.Canonical.GeomBounds17
public import ConvexUnfolding.Nets.Canonical.GeomBounds18
public import ConvexUnfolding.Nets.Canonical.GeomBounds19
public import ConvexUnfolding.Nets.Canonical.GeomBounds20
public import ConvexUnfolding.Nets.Canonical.GeomBounds21
public import ConvexUnfolding.Nets.Canonical.GeomBounds22
public import ConvexUnfolding.Nets.Canonical.GeomBounds23
public import ConvexUnfolding.Nets.Canonical.GeomBounds24
public import ConvexUnfolding.Nets.Canonical.GeomBounds25
public import ConvexUnfolding.Nets.Canonical.GeomBounds26
public import ConvexUnfolding.Nets.Canonical.GeomBounds27
public import ConvexUnfolding.Nets.Canonical.GeomBounds28

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Fixed canonical geometry bounds

Every inequality concerns the unchanged inherited canonical triangle table.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

theorem geometry_checked (q : Nat) (hq : q<1797) : geometryCheck q=true := by
  by_cases h0 : q<64
  · exact List.all_eq_true.mp geometry_bounds_0 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1 : q<128
  · exact List.all_eq_true.mp geometry_bounds_1 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2 : q<192
  · exact List.all_eq_true.mp geometry_bounds_2 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h3 : q<256
  · exact List.all_eq_true.mp geometry_bounds_3 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h4 : q<320
  · exact List.all_eq_true.mp geometry_bounds_4 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h5 : q<384
  · exact List.all_eq_true.mp geometry_bounds_5 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h6 : q<448
  · exact List.all_eq_true.mp geometry_bounds_6 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h7 : q<512
  · exact List.all_eq_true.mp geometry_bounds_7 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h8 : q<576
  · exact List.all_eq_true.mp geometry_bounds_8 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h9 : q<640
  · exact List.all_eq_true.mp geometry_bounds_9 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h10 : q<704
  · exact List.all_eq_true.mp geometry_bounds_10 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h11 : q<768
  · exact List.all_eq_true.mp geometry_bounds_11 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h12 : q<832
  · exact List.all_eq_true.mp geometry_bounds_12 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h13 : q<896
  · exact List.all_eq_true.mp geometry_bounds_13 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h14 : q<960
  · exact List.all_eq_true.mp geometry_bounds_14 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h15 : q<1024
  · exact List.all_eq_true.mp geometry_bounds_15 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h16 : q<1088
  · exact List.all_eq_true.mp geometry_bounds_16 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h17 : q<1152
  · exact List.all_eq_true.mp geometry_bounds_17 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h18 : q<1216
  · exact List.all_eq_true.mp geometry_bounds_18 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h19 : q<1280
  · exact List.all_eq_true.mp geometry_bounds_19 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h20 : q<1344
  · exact List.all_eq_true.mp geometry_bounds_20 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h21 : q<1408
  · exact List.all_eq_true.mp geometry_bounds_21 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h22 : q<1472
  · exact List.all_eq_true.mp geometry_bounds_22 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h23 : q<1536
  · exact List.all_eq_true.mp geometry_bounds_23 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h24 : q<1600
  · exact List.all_eq_true.mp geometry_bounds_24 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h25 : q<1664
  · exact List.all_eq_true.mp geometry_bounds_25 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h26 : q<1728
  · exact List.all_eq_true.mp geometry_bounds_26 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h27 : q<1792
  · exact List.all_eq_true.mp geometry_bounds_27 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp geometry_bounds_28 q (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.geometry_checked
