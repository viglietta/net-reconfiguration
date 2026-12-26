module
public import ConvexUnfolding.Nets.Canonical.WFloorCheck0
public import ConvexUnfolding.Nets.Canonical.WFloorCheck1
public import ConvexUnfolding.Nets.Canonical.WFloorCheck2
public import ConvexUnfolding.Nets.Canonical.WFloorCheck3
public import ConvexUnfolding.Nets.Canonical.WFloorCheck4
public import ConvexUnfolding.Nets.Canonical.WFloorCheck5
public import ConvexUnfolding.Nets.Canonical.WPureJointCoverage
public import ConvexUnfolding.Nets.Canonical.WEtaA9_0
public import ConvexUnfolding.Nets.Canonical.WEtaA9_1
public import ConvexUnfolding.Nets.Canonical.WEtaA9_2
public import ConvexUnfolding.Nets.Canonical.WEtaA9_3
public import ConvexUnfolding.Nets.Canonical.WEtaA9_4
public import ConvexUnfolding.Nets.Canonical.WEtaA9_5
public import ConvexUnfolding.Nets.Canonical.WEtaA9_6
public import ConvexUnfolding.Nets.Canonical.WEtaA9_7
public import ConvexUnfolding.Nets.Canonical.WEtaA9_8
public import ConvexUnfolding.Nets.Canonical.WEtaA9_9
public import ConvexUnfolding.Nets.Canonical.WCertA9
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
Integer lower bounds on the inherited positive pure coefficient.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.FloorRows
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
noncomputable section
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ConvexUnfolding.SectionJ.Canonical.WSlot9

theorem allFloors (j : Nat) (hj : j<361) : floorChunk j=true := by
  by_cases z : j<64
  · exact floorBlock0 j (by omega) z
  by_cases z : j<128
  · exact floorBlock1 j (by omega) z
  by_cases z : j<192
  · exact floorBlock2 j (by omega) z
  by_cases z : j<256
  · exact floorBlock3 j (by omega) z
  by_cases z : j<320
  · exact floorBlock4 j (by omega) z
  exact floorBlock5 j (by omega) hj

theorem pure_all (j : Nat) (hj : j<361) :
    (rpA.getD j []).all (fun c => boundedRowTest fcA WSlot9.value 1750 9 c (loPure 9))=true := by
  apply List.all_eq_true.mpr
  intro c hc
  have bounds := List.all_eq_true.mp (PureKeys.all_joint_chunks j hj) c hc
  simp only [PureKeys.jointTest,Bool.and_eq_true,decide_eq_true_eq] at bounds
  have pass := List.all_eq_true.mp (allFloors j hj) c hc
  have q := floor_row_lower WSlot9.value cached cached_is_floor c (of_decide_eq_true pass)
  change (decide (dA c<1750) && decide (dB c<1750) && decide (muC≤rowC fcA WSlot9.value c))=true
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true bounds.1.1,decide_eq_true bounds.1.2⟩,decide_eq_true q⟩

theorem eta_all (j : Nat) (hj : j < 2483) :
    boundedRowTest fcA value 1750 9 (etaRec j).1 (etaLo (etaRec j) 9) = true := by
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

theorem virtual_all : vrListA.all (boundedVirtualTest value 1750 9) = true := by decide +kernel

theorem positive_slot : slotOK fcA stepsA rpA etListA vrListA 9 = true := by
  apply slotOK_of_witness fcA stepsA value 1750 9 rpA etListA vrListA field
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


#print axioms positive_slot

end
end ConvexUnfolding.SectionJ.Canonical.FloorRows
