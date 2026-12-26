module

public import ConvexUnfolding.Nets.Canonical.WParameters
public import ConvexUnfolding.Nets.Canonical.ReliefScale
public import ConvexUnfolding.Nets.PropW.FieldRun

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Nominal W heights and the selected reference profile

For each of the 946 compact table vertices, the finite height coefficients
agree with the signed support table of its original label. Label 901 carries
the actual first source height. The active guard contribution to each height
is bounded uniformly, even when a fixed label has several compact copies.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionH.FixedSupport.Cert (glob)
open ConvexUnfolding.SectionC.FixedGuardConstruction (sourceShift)

noncomputable section

def wLabelHeightCheck (j : Nat) : Bool :=
  let r := heightRecord j
  let p := lk 0 hgtT (3*j+1)
  decide (p<4) && recordSupport r p &&
    decide (zz (lk 0 hgtT (3*j))=r.h0.val) &&
    decide (zz (lk 0 hgtT (3*j+2))=(heightCoeff r p).val)

private theorem wHeightDen : dhC=glob.dh := rfl

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem w_label_range_0 : (List.range' 0 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_1 : (List.range' 32 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_2 : (List.range' 64 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_3 : (List.range' 96 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_4 : (List.range' 128 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_5 : (List.range' 160 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_6 : (List.range' 192 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_7 : (List.range' 224 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_8 : (List.range' 256 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_9 : (List.range' 288 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_10 : (List.range' 320 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_11 : (List.range' 352 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_12 : (List.range' 384 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_13 : (List.range' 416 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_14 : (List.range' 448 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_15 : (List.range' 480 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_16 : (List.range' 512 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_17 : (List.range' 544 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_18 : (List.range' 576 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_19 : (List.range' 608 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_20 : (List.range' 640 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_21 : (List.range' 672 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_22 : (List.range' 704 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_23 : (List.range' 736 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_24 : (List.range' 768 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_25 : (List.range' 800 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_26 : (List.range' 832 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_27 : (List.range' 864 32).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_label_range_28 : (List.range' 896 5).all wLabelHeightCheck=true := by
  decide +kernel

private theorem w_fixed_label_ok (j : Nat) (hj : j<901) : wLabelHeightCheck j=true := by
  by_cases h0 : j<32
  · exact List.all_eq_true.mp w_label_range_0 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1 : j<64
  · exact List.all_eq_true.mp w_label_range_1 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2 : j<96
  · exact List.all_eq_true.mp w_label_range_2 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h3 : j<128
  · exact List.all_eq_true.mp w_label_range_3 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h4 : j<160
  · exact List.all_eq_true.mp w_label_range_4 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h5 : j<192
  · exact List.all_eq_true.mp w_label_range_5 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h6 : j<224
  · exact List.all_eq_true.mp w_label_range_6 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h7 : j<256
  · exact List.all_eq_true.mp w_label_range_7 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h8 : j<288
  · exact List.all_eq_true.mp w_label_range_8 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h9 : j<320
  · exact List.all_eq_true.mp w_label_range_9 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h10 : j<352
  · exact List.all_eq_true.mp w_label_range_10 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h11 : j<384
  · exact List.all_eq_true.mp w_label_range_11 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h12 : j<416
  · exact List.all_eq_true.mp w_label_range_12 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h13 : j<448
  · exact List.all_eq_true.mp w_label_range_13 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h14 : j<480
  · exact List.all_eq_true.mp w_label_range_14 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h15 : j<512
  · exact List.all_eq_true.mp w_label_range_15 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h16 : j<544
  · exact List.all_eq_true.mp w_label_range_16 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h17 : j<576
  · exact List.all_eq_true.mp w_label_range_17 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h18 : j<608
  · exact List.all_eq_true.mp w_label_range_18 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h19 : j<640
  · exact List.all_eq_true.mp w_label_range_19 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h20 : j<672
  · exact List.all_eq_true.mp w_label_range_20 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h21 : j<704
  · exact List.all_eq_true.mp w_label_range_21 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h22 : j<736
  · exact List.all_eq_true.mp w_label_range_22 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h23 : j<768
  · exact List.all_eq_true.mp w_label_range_23 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h24 : j<800
  · exact List.all_eq_true.mp w_label_range_24 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h25 : j<832
  · exact List.all_eq_true.mp w_label_range_25 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h26 : j<864
  · exact List.all_eq_true.mp w_label_range_26 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h27 : j<896
  · exact List.all_eq_true.mp w_label_range_27 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp w_label_range_28 j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

private theorem w_compact_label_range : (List.range 946).all (fun i => decide (labOf i≤901))=true := by
  decide +kernel

theorem w_fixed_height_eq (t θ : Nat → Rat) (ht : ∀ p, p<4 → θ p=t p)
    (i : Nat) (hi : labOf i<901) :
    hgt θ i=recordBaseHeight glob (heightRecord (labOf i)) t := by
  have hh := w_fixed_label_ok (labOf i) hi
  simp only [wLabelHeightCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hp,hs⟩,hc⟩,hd⟩ := hh
  rw [recordBaseHeight_affine glob (heightRecord (labOf i)) (hP i) (hP i) hs hp (Or.inr rfl) t]
  unfold hgt hC hD
  rw [hc,hd,wHeightDen,ht (hP i) hp]
  rfl

theorem w_fixed_height (x : W) (o : SectionD.BinarySourceAssembly.Output)
    (i : Nat) (hi : labOf i<901) :
    hgt (wParameters x o) i=
      baseHeight (srcN x) (inputParameters x) (sourceShift (srcN x) (labOf i)) := by
  rw [baseHeight_shift]
  exact w_fixed_height_eq _ _ (wParameters_fixed x o) i hi

theorem w_source_height_eq (θ : Nat → Rat) (i : Nat) (hi : labOf i=901) :
    hgt θ i=θ 4 := by
  have h0 : hC i=0 := by unfold hC; rw [hi]; decide +kernel
  have h1 : hD i=1 := by unfold hD; rw [hi]; decide +kernel
  have h4 : hP i=4 := by unfold hP; rw [hi]; decide +kernel
  rw [hgt,h0,h1,h4,Rat.zero_add,Rat.mul_one]

theorem w_source_height (x : W) (o : SectionD.BinarySourceAssembly.Output)
    (i : Nat) (hi : labOf i=901) : hgt (wParameters x o) i=Ext.refH o 285 :=
  w_source_height_eq _ i hi

/-- Extract the actual profile correction on every compact W vertex. -/
theorem w_height_profile (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) (hi : i<946) :
    ∃ d : Rat, 0≤d ∧ d≤7 ∧ Ext.refH o (wOriginalLabel x i)=
      hgt (wParameters x o) i+inputProfileScale x*d := by
  have hm : labOf i≤901 := of_decide_eq_true
    (List.all_eq_true.mp w_compact_label_range i (List.mem_range.mpr hi))
  by_cases hs : labOf i=901
  · refine ⟨0,by decide,by decide,?_⟩
    rw [wOriginalLabel,if_pos hs,w_source_height x o i hs,Rat.mul_zero,Rat.add_zero]
  · have hj : labOf i<901 := by omega
    rw [wOriginalLabel,if_neg hs,w_fixed_height x o i hj]
    exact final_height_perturbation H x src hx o hr (labOf i) hj

theorem w_height_error (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) (hi : i<946) :
    (Ext.refH o (wOriginalLabel x i)-hgt (wParameters x o) i).abs≤
      Perturb.heightError (srcN x) (srcT x) := by
  obtain ⟨d,hl,hu,h⟩ := w_height_profile H x src hx o hr i hi
  have ht : 1≤srcT x := by rw [Interface.srcT_of_parse hx]; exact ReliefSelection.sourceT_pos src hx
  have hn := (Perturb.heightError_bounds (srcN x) (srcT x) ht).1
  have he := Perturb.inputProfileScale_error x
  have hp : 0≤inputProfileScale x := by grind
  have hd : 0≤inputProfileScale x*d := Rat.mul_nonneg hp hl
  have hm := Rat.mul_le_mul_of_nonneg_left hu hp
  rw [h]
  apply abs_le_of <;> grind

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_height_error
