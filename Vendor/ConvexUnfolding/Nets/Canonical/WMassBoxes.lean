module

public import ConvexUnfolding.Nets.Canonical.WMassBox0
public import ConvexUnfolding.Nets.Canonical.WMassBox1
public import ConvexUnfolding.Nets.Canonical.WMassBox2
public import ConvexUnfolding.Nets.Canonical.WMassBox3

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Source-mass box bounds on every eta and virtual row
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.WMassBox

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

theorem eta_box_index (i : Nat) (hi : i < 2483) : rowCertOK (massRowPoly (etaLo (etaRec i))) = true := by
  by_cases h0 : i < 128
  · exact group0 i (by omega) h0
  by_cases h1 : i < 256
  · exact group1 i (by omega) h1
  by_cases h2 : i < 384
  · exact group2 i (by omega) h2
  by_cases h3 : i < 512
  · exact group3 i (by omega) h3
  by_cases h4 : i < 640
  · exact group4 i (by omega) h4
  by_cases h5 : i < 768
  · exact group5 i (by omega) h5
  by_cases h6 : i < 896
  · exact group6 i (by omega) h6
  by_cases h7 : i < 1024
  · exact group7 i (by omega) h7
  by_cases h8 : i < 1152
  · exact group8 i (by omega) h8
  by_cases h9 : i < 1280
  · exact group9 i (by omega) h9
  by_cases h10 : i < 1408
  · exact group10 i (by omega) h10
  by_cases h11 : i < 1536
  · exact group11 i (by omega) h11
  by_cases h12 : i < 1664
  · exact group12 i (by omega) h12
  by_cases h13 : i < 1792
  · exact group13 i (by omega) h13
  by_cases h14 : i < 1920
  · exact group14 i (by omega) h14
  by_cases h15 : i < 2048
  · exact group15 i (by omega) h15
  by_cases h16 : i < 2176
  · exact group16 i (by omega) h16
  by_cases h17 : i < 2304
  · exact group17 i (by omega) h17
  by_cases h18 : i < 2432
  · exact group18 i (by omega) h18
  exact group19 i (by omega) hi

theorem eta_box (e : EtaRec) (he : e ∈ etListA) : rowCertOK (massRowPoly (etaLo e)) = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact eta_box_index i (List.mem_range.mp hi)

theorem virtual_boxes : vrListA.all (fun v => rowCertOK (massRowPoly (vrLo v))) = true := by decide +kernel

theorem virtual_box (v : VRow) (hv : v ∈ vrListA) : rowCertOK (massRowPoly (vrLo v)) = true :=
  List.all_eq_true.mp virtual_boxes v hv

end ConvexUnfolding.SectionJ.Canonical.WMassBox

#print axioms ConvexUnfolding.SectionJ.Canonical.WMassBox.eta_box

#print axioms ConvexUnfolding.SectionJ.Canonical.WMassBox.virtual_box
