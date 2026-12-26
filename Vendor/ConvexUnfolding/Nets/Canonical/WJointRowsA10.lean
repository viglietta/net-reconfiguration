module
public import ConvexUnfolding.Nets.Canonical.WPureJointCoverage
public import ConvexUnfolding.Nets.Canonical.WPureJointSlot10
public import ConvexUnfolding.Nets.Canonical.WCertA10
public import ConvexUnfolding.Nets.Canonical.WEtaA10Group0
public import ConvexUnfolding.Nets.Canonical.WEtaA10Group1

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Assemble the common pure-row proof with independently checked eta and virtual rows.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.PureKeys.S10
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.TriangleSemantics
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

open ConvexUnfolding.SectionJ.Canonical.WSlot10

theorem pure_all (j : Nat) (hj : j<361) : (rpA.getD j []).all (fun c => boundedRowTest fcA WSlot10.value 1750 10 c (loPure 10))=true := pure_from_joint j (all_joint_chunks j hj)

theorem eta_all (j : Nat) (hj : j < 2483) :
    boundedRowTest fcA value 1750 10 (etaRec j).1 (heightSlotLower (etaLo (etaRec j)) 10) = true := by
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

theorem virtual_all : vrListA.all (boundedMassVirtualTest value 1750) = true := by decide +kernel

theorem pure_slot (ch : List Nat) (hm : ch∈rpA) (c : Nat) (hc : c∈ch) :
    slotTest 10 (rowC fcA (slotF fcA stepsA 10) c) (loPure 10)=true := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hm
  have hlen : rpA.length=361 := by decide +kernel
  have hd : rpA.getD i []=rpA[i] := by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; rfl
  have ht := pure_all i (by omega)
  rw [hd] at ht
  exact boundedRowTest_transfer fcA value _ 1750 10 c _ field (List.all_eq_true.mp ht c hc)

theorem eta_slot (e : EtaRec) (he : e∈etListA) :
    slotTest 10 (rowC fcA (slotF fcA stepsA 10) e.1) (heightSlotLower (etaLo e) 10)=true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact boundedRowTest_transfer fcA value _ 1750 10 _ _ field (eta_all i (List.mem_range.mp hi))

theorem virtual_slot (v : VRow) (hv : v∈vrListA) :
    slotTest 10 (vrC (slotF fcA stepsA 10) v) (heightSlotLower (vrLo v) 10)=true :=
  boundedMassVirtualTest_transfer value _ 1750 v field (List.all_eq_true.mp virtual_all v hv)


#print axioms eta_slot

end ConvexUnfolding.SectionJ.Canonical.PureKeys.S10
