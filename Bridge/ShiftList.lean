import Bridge.ShiftTest

namespace Bridge.Shift
set_option maxHeartbeats 24000000
set_option maxRecDepth 100000

private theorem range0 : (List.range' 0 64).all check = true := by decide +kernel
private theorem range64 : (List.range' 64 64).all check = true := by decide +kernel
private theorem range128 : (List.range' 128 64).all check = true := by decide +kernel
private theorem range192 : (List.range' 192 64).all check = true := by decide +kernel
private theorem range256 : (List.range' 256 64).all check = true := by decide +kernel
private theorem range320 : (List.range' 320 64).all check = true := by decide +kernel
private theorem range384 : (List.range' 384 64).all check = true := by decide +kernel
private theorem range448 : (List.range' 448 64).all check = true := by decide +kernel
private theorem range512 : (List.range' 512 64).all check = true := by decide +kernel
private theorem range576 : (List.range' 576 64).all check = true := by decide +kernel
private theorem range640 : (List.range' 640 64).all check = true := by decide +kernel
private theorem range704 : (List.range' 704 64).all check = true := by decide +kernel
private theorem range768 : (List.range' 768 64).all check = true := by decide +kernel
private theorem range832 : (List.range' 832 64).all check = true := by decide +kernel
private theorem range896 : (List.range' 896 64).all check = true := by decide +kernel
private theorem range960 : (List.range' 960 64).all check = true := by decide +kernel
private theorem range1024 : (List.range' 1024 64).all check = true := by decide +kernel
private theorem range1088 : (List.range' 1088 64).all check = true := by decide +kernel
private theorem range1152 : (List.range' 1152 64).all check = true := by decide +kernel
private theorem range1216 : (List.range' 1216 64).all check = true := by decide +kernel
private theorem range1280 : (List.range' 1280 64).all check = true := by decide +kernel
private theorem range1344 : (List.range' 1344 64).all check = true := by decide +kernel
private theorem range1408 : (List.range' 1408 64).all check = true := by decide +kernel
private theorem range1472 : (List.range' 1472 64).all check = true := by decide +kernel
private theorem range1536 : (List.range' 1536 64).all check = true := by decide +kernel
private theorem range1600 : (List.range' 1600 64).all check = true := by decide +kernel
private theorem range1664 : (List.range' 1664 64).all check = true := by decide +kernel
private theorem range1728 : (List.range' 1728 64).all check = true := by decide +kernel
private theorem range1792 : (List.range' 1792 61).all check = true := by decide +kernel

private theorem part {i lo n : Nat} (pass : (List.range' lo n).all check = true)
    (low : lo ≤ i) (high : i < lo+n) : check i = true :=
  List.all_eq_true.mp pass i (List.mem_range'_1.mpr ⟨low,high⟩)

theorem pass (i : Nat) (hi : i < 1853) : check i = true := by
  by_cases h0 : i < 64
  · exact part range0 (by omega) h0
  by_cases h64 : i < 128
  · exact part range64 (by omega) h64
  by_cases h128 : i < 192
  · exact part range128 (by omega) h128
  by_cases h192 : i < 256
  · exact part range192 (by omega) h192
  by_cases h256 : i < 320
  · exact part range256 (by omega) h256
  by_cases h320 : i < 384
  · exact part range320 (by omega) h320
  by_cases h384 : i < 448
  · exact part range384 (by omega) h384
  by_cases h448 : i < 512
  · exact part range448 (by omega) h448
  by_cases h512 : i < 576
  · exact part range512 (by omega) h512
  by_cases h576 : i < 640
  · exact part range576 (by omega) h576
  by_cases h640 : i < 704
  · exact part range640 (by omega) h640
  by_cases h704 : i < 768
  · exact part range704 (by omega) h704
  by_cases h768 : i < 832
  · exact part range768 (by omega) h768
  by_cases h832 : i < 896
  · exact part range832 (by omega) h832
  by_cases h896 : i < 960
  · exact part range896 (by omega) h896
  by_cases h960 : i < 1024
  · exact part range960 (by omega) h960
  by_cases h1024 : i < 1088
  · exact part range1024 (by omega) h1024
  by_cases h1088 : i < 1152
  · exact part range1088 (by omega) h1088
  by_cases h1152 : i < 1216
  · exact part range1152 (by omega) h1152
  by_cases h1216 : i < 1280
  · exact part range1216 (by omega) h1216
  by_cases h1280 : i < 1344
  · exact part range1280 (by omega) h1280
  by_cases h1344 : i < 1408
  · exact part range1344 (by omega) h1344
  by_cases h1408 : i < 1472
  · exact part range1408 (by omega) h1408
  by_cases h1472 : i < 1536
  · exact part range1472 (by omega) h1472
  by_cases h1536 : i < 1600
  · exact part range1536 (by omega) h1536
  by_cases h1600 : i < 1664
  · exact part range1600 (by omega) h1600
  by_cases h1664 : i < 1728
  · exact part range1664 (by omega) h1664
  by_cases h1728 : i < 1792
  · exact part range1728 (by omega) h1728
  exact part range1792 (by omega) hi

end Bridge.Shift
