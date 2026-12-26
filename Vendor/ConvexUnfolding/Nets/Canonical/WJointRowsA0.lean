module
public import ConvexUnfolding.Nets.Canonical.WPureJointCoverage
public import ConvexUnfolding.Nets.Canonical.WPureJointSlot0
public import ConvexUnfolding.Nets.Canonical.WCertA0
public import ConvexUnfolding.Nets.Canonical.WEtaA0_0
public import ConvexUnfolding.Nets.Canonical.WEtaA0_1
public import ConvexUnfolding.Nets.Canonical.WEtaA0_2
public import ConvexUnfolding.Nets.Canonical.WEtaA0_3
public import ConvexUnfolding.Nets.Canonical.WEtaA0_4
public import ConvexUnfolding.Nets.Canonical.WEtaA0_5
public import ConvexUnfolding.Nets.Canonical.WEtaA0_6
public import ConvexUnfolding.Nets.Canonical.WEtaA0_7
public import ConvexUnfolding.Nets.Canonical.WEtaA0_8
public import ConvexUnfolding.Nets.Canonical.WEtaA0_9

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Assemble the common pure-row proof with independently checked eta and virtual rows.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys.S0
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

open ConvexUnfolding.SectionJ.Canonical.WSlot0

theorem pure_all (j : Nat) (hj : j<361) : (rpA.getD j []).all (fun c => boundedRowTest fcA WSlot0.value 1750 0 c (loPure 0))=true := pure_from_joint j (all_joint_chunks j hj)

theorem eta_all (j : Nat) (hj : j < 2483) :
    boundedRowTest fcA value 1750 0 (etaRec j).1 (etaLo (etaRec j) 0) = true := by
  by_cases h0 : j < 256
  · exact etaGroup0 j (by omega) h0
  by_cases h1 : j < 512
  · exact etaGroup1 j (by omega) h1
  by_cases h2 : j < 768
  · exact etaGroup2 j (by omega) h2
  by_cases h3 : j < 1024
  · exact etaGroup3 j (by omega) h3
  by_cases h4 : j < 1280
  · exact etaGroup4 j (by omega) h4
  by_cases h5 : j < 1536
  · exact etaGroup5 j (by omega) h5
  by_cases h6 : j < 1792
  · exact etaGroup6 j (by omega) h6
  by_cases h7 : j < 2048
  · exact etaGroup7 j (by omega) h7
  by_cases h8 : j < 2304
  · exact etaGroup8 j (by omega) h8
  exact etaGroup9 j (by omega) hj

theorem virtual_all : vrListA.all (boundedVirtualTest value 1750 0) = true := by decide +kernel

theorem slot : slotOK fcA stepsA rpA etListA vrListA 0 = true := by
  apply slotOK_of_witness fcA stepsA value 1750 0 rpA etListA vrListA field
  · intro ch hch
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hch
    have hlen : rpA.length = 361 := by decide +kernel
    have he : rpA.getD j [] = rpA[j] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    rw [← he]
    exact pure_all j (by omega)
  · intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    exact eta_all j (List.mem_range.mp hj)
  · exact List.all_eq_true.mp virtual_all


#print axioms slot

end ConvexUnfolding.SectionJ.Canonical.PureKeys.S0
