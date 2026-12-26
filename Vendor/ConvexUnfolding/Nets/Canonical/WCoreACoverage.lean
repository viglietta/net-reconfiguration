module

public import ConvexUnfolding.Nets.Canonical.WCoreACheck0
public import ConvexUnfolding.Nets.Canonical.WCoreACheck1
public import ConvexUnfolding.Nets.Canonical.WCoreACheck2
public import ConvexUnfolding.Nets.Canonical.WCoreACheck3
public import ConvexUnfolding.Nets.Canonical.WCoreACheck4
public import ConvexUnfolding.Nets.Canonical.WCoreACheck5
public import ConvexUnfolding.Nets.Canonical.WCoreACheck6

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Certified comparisons for the touching W core

The low five bits name the separation axis and the side with matched
corners. The remaining fields index the positive packed rows, in units
of fifteen bits per corner comparison.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.IdentCore
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem w_profile_a (i : Nat) (h : i<21839) : wCoreACheck i=true := by
  by_cases h0 : i<350
  · exact List.all_eq_true.mp wCoreAChecked0 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1 : i<700
  · exact List.all_eq_true.mp wCoreAChecked1 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2 : i<1050
  · exact List.all_eq_true.mp wCoreAChecked2 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h3 : i<1400
  · exact List.all_eq_true.mp wCoreAChecked3 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h4 : i<1750
  · exact List.all_eq_true.mp wCoreAChecked4 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h5 : i<2100
  · exact List.all_eq_true.mp wCoreAChecked5 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h6 : i<2450
  · exact List.all_eq_true.mp wCoreAChecked6 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h7 : i<2800
  · exact List.all_eq_true.mp wCoreAChecked7 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h8 : i<3150
  · exact List.all_eq_true.mp wCoreAChecked8 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h9 : i<3500
  · exact List.all_eq_true.mp wCoreAChecked9 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h10 : i<3850
  · exact List.all_eq_true.mp wCoreAChecked10 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h11 : i<4200
  · exact List.all_eq_true.mp wCoreAChecked11 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h12 : i<4550
  · exact List.all_eq_true.mp wCoreAChecked12 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h13 : i<4900
  · exact List.all_eq_true.mp wCoreAChecked13 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h14 : i<5250
  · exact List.all_eq_true.mp wCoreAChecked14 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h15 : i<5600
  · exact List.all_eq_true.mp wCoreAChecked15 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h16 : i<5950
  · exact List.all_eq_true.mp wCoreAChecked16 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h17 : i<6300
  · exact List.all_eq_true.mp wCoreAChecked17 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h18 : i<6650
  · exact List.all_eq_true.mp wCoreAChecked18 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h19 : i<7000
  · exact List.all_eq_true.mp wCoreAChecked19 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h20 : i<7350
  · exact List.all_eq_true.mp wCoreAChecked20 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h21 : i<7700
  · exact List.all_eq_true.mp wCoreAChecked21 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h22 : i<8050
  · exact List.all_eq_true.mp wCoreAChecked22 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h23 : i<8400
  · exact List.all_eq_true.mp wCoreAChecked23 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h24 : i<8750
  · exact List.all_eq_true.mp wCoreAChecked24 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h25 : i<9100
  · exact List.all_eq_true.mp wCoreAChecked25 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h26 : i<9450
  · exact List.all_eq_true.mp wCoreAChecked26 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h27 : i<9800
  · exact List.all_eq_true.mp wCoreAChecked27 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h28 : i<10150
  · exact List.all_eq_true.mp wCoreAChecked28 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h29 : i<10500
  · exact List.all_eq_true.mp wCoreAChecked29 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h30 : i<10850
  · exact List.all_eq_true.mp wCoreAChecked30 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h31 : i<11200
  · exact List.all_eq_true.mp wCoreAChecked31 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h32 : i<11550
  · exact List.all_eq_true.mp wCoreAChecked32 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h33 : i<11900
  · exact List.all_eq_true.mp wCoreAChecked33 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h34 : i<12250
  · exact List.all_eq_true.mp wCoreAChecked34 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h35 : i<12600
  · exact List.all_eq_true.mp wCoreAChecked35 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h36 : i<12950
  · exact List.all_eq_true.mp wCoreAChecked36 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h37 : i<13300
  · exact List.all_eq_true.mp wCoreAChecked37 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h38 : i<13650
  · exact List.all_eq_true.mp wCoreAChecked38 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h39 : i<14000
  · exact List.all_eq_true.mp wCoreAChecked39 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h40 : i<14350
  · exact List.all_eq_true.mp wCoreAChecked40 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h41 : i<14700
  · exact List.all_eq_true.mp wCoreAChecked41 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h42 : i<15050
  · exact List.all_eq_true.mp wCoreAChecked42 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h43 : i<15400
  · exact List.all_eq_true.mp wCoreAChecked43 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h44 : i<15750
  · exact List.all_eq_true.mp wCoreAChecked44 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h45 : i<16100
  · exact List.all_eq_true.mp wCoreAChecked45 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h46 : i<16450
  · exact List.all_eq_true.mp wCoreAChecked46 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h47 : i<16800
  · exact List.all_eq_true.mp wCoreAChecked47 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h48 : i<17150
  · exact List.all_eq_true.mp wCoreAChecked48 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h49 : i<17500
  · exact List.all_eq_true.mp wCoreAChecked49 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h50 : i<17850
  · exact List.all_eq_true.mp wCoreAChecked50 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h51 : i<18200
  · exact List.all_eq_true.mp wCoreAChecked51 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h52 : i<18550
  · exact List.all_eq_true.mp wCoreAChecked52 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h53 : i<18900
  · exact List.all_eq_true.mp wCoreAChecked53 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h54 : i<19250
  · exact List.all_eq_true.mp wCoreAChecked54 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h55 : i<19600
  · exact List.all_eq_true.mp wCoreAChecked55 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h56 : i<19950
  · exact List.all_eq_true.mp wCoreAChecked56 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h57 : i<20300
  · exact List.all_eq_true.mp wCoreAChecked57 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h58 : i<20650
  · exact List.all_eq_true.mp wCoreAChecked58 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h59 : i<21000
  · exact List.all_eq_true.mp wCoreAChecked59 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h60 : i<21350
  · exact List.all_eq_true.mp wCoreAChecked60 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h61 : i<21700
  · exact List.all_eq_true.mp wCoreAChecked61 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h62 : i<21839
  · exact List.all_eq_true.mp wCoreAChecked62 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  omega

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_profile_a
