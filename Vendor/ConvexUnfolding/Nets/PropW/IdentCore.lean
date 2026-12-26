module

public import ConvexUnfolding.Nets.PropW.IdentCoreA1

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W, item 3: the identity half of the touching core of `e0`, kernel-checked

Module `ConvexUnfolding.Nets.PropW.IdentCore`, namespace `ConvexUnfolding.SectionI.PropW.IdentCore`.

The kernel runs `IdentCheck.coreOK` on all 21,839 (A) and 363 (B) touching pairs of the flat layouts of
`ConvexUnfolding.Nets.PropW.FlatData` (the corner-by-corner census the reference program), and `hingeOK` on the
1,749 (A) and 48 (B) retained hinges inside the assemblies. The A chunks are in `ConvexUnfolding.Nets.PropW.IdentCoreA0`/`A1` (definitions `labIA`, `hsA`, `hsB`, `coreA`, `coreB` there).
Main theorems:

* `coreA_ok`, `coreB_ok`: every core entry passes `coreOK`; with `IdentCheck.coreOK_sound` this gives, for
  each touching pair, an integer edge axis weakly separating the two faces, and for every zero corner of the
  second face either a row mark (W4) or, in EVERY development `q` that glues the listed hinges
  (`HingeGlued`), coincidence with a corner of the first face (`identA`, `identB`);
* `hingesA_retained`, `hingesB_retained`: every listed hinge is a retained local pair of `e0`.

Row marks: A 14,035 zero corners (318 cut edges × 2, 507 one-glued-end edges × 1, 12,892 vertices × 1);
B 213. Identity zeros: A 10,378, B 218. -/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.IdentCore

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatData
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.FlatBind
open ConvexUnfolding.SectionI.PropW.IdentCheck ConvexUnfolding.SectionI.PropW.IdentData

theorem cB0 : (List.range 363).all (fun k => coreOK nB pt faceB' hsB 48 labB (coreB k))=true := by
  decide +kernel
theorem hA : hingeOK hsA locA 1749=true := by decide +kernel
theorem hB : hingeOK hsB locB 48=true := by decide +kernel

theorem coreA_ok (k : Nat) (hk : k<21839) : coreOK nA pt faceA' hsA 1749 labIA (coreA k)=true := by
  by_cases h0 : k<400
  · exact List.all_eq_true.mp cA0 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h1 : k<800
  · exact List.all_eq_true.mp cA1 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h2 : k<1200
  · exact List.all_eq_true.mp cA2 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h3 : k<1600
  · exact List.all_eq_true.mp cA3 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h4 : k<2000
  · exact List.all_eq_true.mp cA4 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h5 : k<2400
  · exact List.all_eq_true.mp cA5 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h6 : k<2800
  · exact List.all_eq_true.mp cA6 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h7 : k<3200
  · exact List.all_eq_true.mp cA7 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h8 : k<3600
  · exact List.all_eq_true.mp cA8 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h9 : k<4000
  · exact List.all_eq_true.mp cA9 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h10 : k<4400
  · exact List.all_eq_true.mp cA10 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h11 : k<4800
  · exact List.all_eq_true.mp cA11 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h12 : k<5200
  · exact List.all_eq_true.mp cA12 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h13 : k<5600
  · exact List.all_eq_true.mp cA13 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h14 : k<6000
  · exact List.all_eq_true.mp cA14 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h15 : k<6400
  · exact List.all_eq_true.mp cA15 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h16 : k<6800
  · exact List.all_eq_true.mp cA16 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h17 : k<7200
  · exact List.all_eq_true.mp cA17 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h18 : k<7600
  · exact List.all_eq_true.mp cA18 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h19 : k<8000
  · exact List.all_eq_true.mp cA19 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h20 : k<8400
  · exact List.all_eq_true.mp cA20 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h21 : k<8800
  · exact List.all_eq_true.mp cA21 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h22 : k<9200
  · exact List.all_eq_true.mp cA22 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h23 : k<9600
  · exact List.all_eq_true.mp cA23 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h24 : k<10000
  · exact List.all_eq_true.mp cA24 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h25 : k<10400
  · exact List.all_eq_true.mp cA25 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h26 : k<10800
  · exact List.all_eq_true.mp cA26 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h27 : k<11200
  · exact List.all_eq_true.mp cA27 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h28 : k<11600
  · exact List.all_eq_true.mp cA28 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h29 : k<12000
  · exact List.all_eq_true.mp cA29 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h30 : k<12400
  · exact List.all_eq_true.mp cA30 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h31 : k<12800
  · exact List.all_eq_true.mp cA31 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h32 : k<13200
  · exact List.all_eq_true.mp cA32 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h33 : k<13600
  · exact List.all_eq_true.mp cA33 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h34 : k<14000
  · exact List.all_eq_true.mp cA34 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h35 : k<14400
  · exact List.all_eq_true.mp cA35 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h36 : k<14800
  · exact List.all_eq_true.mp cA36 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h37 : k<15200
  · exact List.all_eq_true.mp cA37 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h38 : k<15600
  · exact List.all_eq_true.mp cA38 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h39 : k<16000
  · exact List.all_eq_true.mp cA39 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h40 : k<16400
  · exact List.all_eq_true.mp cA40 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h41 : k<16800
  · exact List.all_eq_true.mp cA41 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h42 : k<17200
  · exact List.all_eq_true.mp cA42 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h43 : k<17600
  · exact List.all_eq_true.mp cA43 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h44 : k<18000
  · exact List.all_eq_true.mp cA44 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h45 : k<18400
  · exact List.all_eq_true.mp cA45 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h46 : k<18800
  · exact List.all_eq_true.mp cA46 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h47 : k<19200
  · exact List.all_eq_true.mp cA47 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h48 : k<19600
  · exact List.all_eq_true.mp cA48 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h49 : k<20000
  · exact List.all_eq_true.mp cA49 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h50 : k<20400
  · exact List.all_eq_true.mp cA50 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h51 : k<20800
  · exact List.all_eq_true.mp cA51 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h52 : k<21200
  · exact List.all_eq_true.mp cA52 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h53 : k<21600
  · exact List.all_eq_true.mp cA53 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  by_cases h54 : k<21839
  · exact List.all_eq_true.mp cA54 k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  omega

theorem coreB_ok (k : Nat) (hk : k<363) : coreOK nB pt faceB' hsB 48 labB (coreB k)=true :=
  List.all_eq_true.mp cB0 k (List.mem_range.mpr hk)

/-- **Identity half, A.** For every touching pair `k` of A and every development `q` gluing the retained
hinges of A, each zero corner of the second face on the axis is row-marked or equals a corner of the first. -/
theorem identA (k : Nat) (hk : k<21839) (c : Nat) (hc : c<3)
    (hz : isd (axisOf pt faceA' (coreA k)).1 (axisOf pt faceA' (coreA k)).2 (pt (sel (faceA' (coreA k).2.1) c))=0) :
    ((coreA k).2.2.2.2.1/2^c)%2=1 ∨
      ∀ q, HingeGlued q hsA 1749 labIA → ∃ d, d<3 ∧ cq q (3*(coreA k).1+d)=cq q (3*(coreA k).2.1+c) :=
  (coreOK_sound _ _ _ _ _ _ _ (coreA_ok k hk)).2.2.2.2.2.2 c hc hz

theorem identB (k : Nat) (hk : k<363) (c : Nat) (hc : c<3)
    (hz : isd (axisOf pt faceB' (coreB k)).1 (axisOf pt faceB' (coreB k)).2 (pt (sel (faceB' (coreB k).2.1) c))=0) :
    ((coreB k).2.2.2.2.1/2^c)%2=1 ∨
      ∀ q, HingeGlued q hsB 48 labB → ∃ d, d<3 ∧ cq q (3*(coreB k).1+d)=cq q (3*(coreB k).2.1+c) :=
  (coreOK_sound _ _ _ _ _ _ _ (coreB_ok k hk)).2.2.2.2.2.2 c hc hz

theorem hingesA_retained (h : Nat) (hh : h<1749) :
    (locA (hsA h).1, locA (hsA h).2.1) ∈ Ext.localPairs CanB.e0 ∨
    (locA (hsA h).2.1, locA (hsA h).1) ∈ Ext.localPairs CanB.e0 :=
  hingeOK_sound hsA locA 1749 hA h hh

theorem hingesB_retained (h : Nat) (hh : h<48) :
    (locB (hsB h).1, locB (hsB h).2.1) ∈ Ext.localPairs CanB.e0 ∨
    (locB (hsB h).2.1, locB (hsB h).1) ∈ Ext.localPairs CanB.e0 :=
  hingeOK_sound hsB locB 48 hB h hh

end ConvexUnfolding.SectionI.PropW.IdentCore
