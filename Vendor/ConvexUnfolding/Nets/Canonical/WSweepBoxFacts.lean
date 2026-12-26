module
public import ConvexUnfolding.Nets.Canonical.WSweepBoxData
public import ConvexUnfolding.Nets.Canonical.WSweepPagesFast
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.
The indexed integer comparisons imply the original fixed sweep test. -/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.SweepBox
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.IdentCore
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def pageOK (b : Nat) := decide (packedPage b=FastSweep.packed[b]?.getD #[])
def ordOK (b : Nat) := decide (coord b<coord (b+1))

/-- `pageOK` compared as lists: the kernel evaluates list equality much faster than array equality. -/
def pageOKL (b : Nat) := decide ((packedPage b).toList=(FastSweep.packed[b]?.getD #[]).toList)

theorem pageOKL_eq : pageOKL = pageOK := by
  funext b
  unfold pageOKL pageOK
  exact decide_eq_decide.mpr Array.toList_inj

private theorem pages0 : (List.range' 0 32).all pageOK=true := by rw [← pageOKL_eq]; decide +kernel

private theorem pages32 : (List.range' 32 32).all pageOK=true := by rw [← pageOKL_eq]; decide +kernel

private theorem pages64 : (List.range' 64 32).all pageOK=true := by rw [← pageOKL_eq]; decide +kernel

private theorem pages96 : (List.range' 96 32).all pageOK=true := by rw [← pageOKL_eq]; decide +kernel

private theorem pages128 : (List.range' 128 32).all pageOK=true := by rw [← pageOKL_eq]; decide +kernel

private theorem pages160 : (List.range' 160 32).all pageOK=true := by rw [← pageOKL_eq]; decide +kernel

private theorem pages192 : (List.range' 192 32).all pageOK=true := by rw [← pageOKL_eq]; decide +kernel

private theorem pages224 : (List.range' 224 30).all pageOK=true := by rw [← pageOKL_eq]; decide +kernel

theorem pages (i : Nat) (hi : i<254) : pageOK i=true := by
  by_cases h : i<32
  · exact List.all_eq_true.mp pages0 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<64
  · exact List.all_eq_true.mp pages32 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<96
  · exact List.all_eq_true.mp pages64 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<128
  · exact List.all_eq_true.mp pages96 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<160
  · exact List.all_eq_true.mp pages128 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<192
  · exact List.all_eq_true.mp pages160 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<224
  · exact List.all_eq_true.mp pages192 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp pages224 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

private theorem sorted0 : (List.range' 0 64).all ordOK=true := by decide +kernel

private theorem sorted64 : (List.range' 64 64).all ordOK=true := by decide +kernel

private theorem sorted128 : (List.range' 128 64).all ordOK=true := by decide +kernel

private theorem sorted192 : (List.range' 192 64).all ordOK=true := by decide +kernel

private theorem sorted256 : (List.range' 256 64).all ordOK=true := by decide +kernel

private theorem sorted320 : (List.range' 320 64).all ordOK=true := by decide +kernel

private theorem sorted384 : (List.range' 384 64).all ordOK=true := by decide +kernel

private theorem sorted448 : (List.range' 448 64).all ordOK=true := by decide +kernel

private theorem sorted512 : (List.range' 512 64).all ordOK=true := by decide +kernel

private theorem sorted576 : (List.range' 576 64).all ordOK=true := by decide +kernel

private theorem sorted640 : (List.range' 640 64).all ordOK=true := by decide +kernel

private theorem sorted704 : (List.range' 704 38).all ordOK=true := by decide +kernel

theorem sorted (i : Nat) (hi : i<742) : ordOK i=true := by
  by_cases h : i<64
  · exact List.all_eq_true.mp sorted0 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<128
  · exact List.all_eq_true.mp sorted64 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<192
  · exact List.all_eq_true.mp sorted128 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<256
  · exact List.all_eq_true.mp sorted192 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<320
  · exact List.all_eq_true.mp sorted256 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<384
  · exact List.all_eq_true.mp sorted320 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<448
  · exact List.all_eq_true.mp sorted384 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<512
  · exact List.all_eq_true.mp sorted448 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<576
  · exact List.all_eq_true.mp sorted512 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<640
  · exact List.all_eq_true.mp sorted576 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<704
  · exact List.all_eq_true.mp sorted640 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp sorted704 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

private theorem metadata0 : (List.range' 0 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata64 : (List.range' 64 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata128 : (List.range' 128 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata192 : (List.range' 192 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata256 : (List.range' 256 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata320 : (List.range' 320 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata384 : (List.range' 384 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata448 : (List.range' 448 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata512 : (List.range' 512 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata576 : (List.range' 576 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata640 : (List.range' 640 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata704 : (List.range' 704 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata768 : (List.range' 768 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata832 : (List.range' 832 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata896 : (List.range' 896 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata960 : (List.range' 960 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1024 : (List.range' 1024 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1088 : (List.range' 1088 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1152 : (List.range' 1152 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1216 : (List.range' 1216 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1280 : (List.range' 1280 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1344 : (List.range' 1344 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1408 : (List.range' 1408 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1472 : (List.range' 1472 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1536 : (List.range' 1536 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1600 : (List.range' 1600 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1664 : (List.range' 1664 64).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

private theorem metadata1728 : (List.range' 1728 22).all metaOK=true := by rw [← SweepFast.metaOKF_eq]; decide +kernel

theorem metadata (i : Nat) (hi : i<1750) : metaOK i=true := by
  by_cases h : i<64
  · exact List.all_eq_true.mp metadata0 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<128
  · exact List.all_eq_true.mp metadata64 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<192
  · exact List.all_eq_true.mp metadata128 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<256
  · exact List.all_eq_true.mp metadata192 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<320
  · exact List.all_eq_true.mp metadata256 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<384
  · exact List.all_eq_true.mp metadata320 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<448
  · exact List.all_eq_true.mp metadata384 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<512
  · exact List.all_eq_true.mp metadata448 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<576
  · exact List.all_eq_true.mp metadata512 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<640
  · exact List.all_eq_true.mp metadata576 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<704
  · exact List.all_eq_true.mp metadata640 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<768
  · exact List.all_eq_true.mp metadata704 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<832
  · exact List.all_eq_true.mp metadata768 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<896
  · exact List.all_eq_true.mp metadata832 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<960
  · exact List.all_eq_true.mp metadata896 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1024
  · exact List.all_eq_true.mp metadata960 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1088
  · exact List.all_eq_true.mp metadata1024 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1152
  · exact List.all_eq_true.mp metadata1088 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1216
  · exact List.all_eq_true.mp metadata1152 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1280
  · exact List.all_eq_true.mp metadata1216 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1344
  · exact List.all_eq_true.mp metadata1280 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1408
  · exact List.all_eq_true.mp metadata1344 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1472
  · exact List.all_eq_true.mp metadata1408 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1536
  · exact List.all_eq_true.mp metadata1472 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1600
  · exact List.all_eq_true.mp metadata1536 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1664
  · exact List.all_eq_true.mp metadata1600 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h : i<1728
  · exact List.all_eq_true.mp metadata1664 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp metadata1728 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)


structure MetaFacts (i : Nat) : Prop where
  faceEq : face (code i)=FastSweep.sweep.face i
  faceLt : face (code i)<1750
  cutEq : cut (code i)=FastSweep.sweep.cut i
  cutLe : cut (code i)≤1750
  bottomLt : bottom (code i)<nCoords
  topLt : top (code i)<nCoords
  bottomEq : coord (bottom (code i))=FastSweep.sweep.bottom i
  topEq : coord (top (code i))=FastSweep.sweep.top i
  baseEq : base (code i)=FastSweep.indexCode i >>> 81

theorem facts (i : Nat) (hi : i<1750) : MetaFacts i := by
  obtain ⟨a,b,c,d,e,f,g,h,j⟩ := of_decide_eq_true (metadata i hi)
  exact ⟨a,b,c,d,e,f,g,h,j⟩

theorem word_eq (r : Nat) : word r=FastSweep.atIndex FastSweep.packed 0 r := by
  let p := r/32
  have hp : packedPage p=FastSweep.packed[p]?.getD #[] := by
    by_cases h : p<254
    · exact of_decide_eq_true (pages p h)
    · have hn : p≥254 := by omega
      have size : FastSweep.packed.size=254 := by decide +kernel
      simp only [packedPage,ite_eq_left hn,Array.getElem?_eq_none (by omega : FastSweep.packed.size≤p),Option.getD_none]
  exact congrArg (fun arr : Array Nat => arr[r%32]?.getD 0) hp

theorem next_eq (i k : Nat) (hi : i<1750) : next (code i) k=FastSweep.sweep.next i k := by
  unfold next
  rw [(facts i hi).baseEq,word_eq]
  rfl

theorem coord_lt (a b : Nat) (hab : a<b) (hb : b<nCoords) : coord a<coord b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : coord b<coord (b+1) := of_decide_eq_true (sorted b (by change b+1<743 at hb; omega))
    by_cases h : a=b
    · rw [h]
      exact step
    · exact Int.lt_trans (ih (by omega) (by omega)) step

end
end ConvexUnfolding.SectionJ.Canonical.SweepBox
