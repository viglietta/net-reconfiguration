module

public import ConvexUnfolding.Nets.Canonical.VertTools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Vertex-list certificate for lower component 2

Generated from inherited literal face/part tables.
Every membership witness is checked in the kernel; chunk binding and the
generic `vertsCert_of_witnesses` theorem produce the inherited certificate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Lower2

open ConvexUnfolding.SectionI.CanB

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

def fs0 : List Nat := [837, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853]
def fs1 : List Nat := [854, 855, 856, 857, 859, 860, 865, 866, 867, 868, 871, 873, 874, 878, 884, 885]
def fs2 : List Nat := [886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901]
def fs3 : List Nat := [902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 917]
def fs4 : List Nat := [918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933]
def fs5 : List Nat := [934, 935, 938, 939, 940, 941, 942, 945, 946, 947, 948, 949, 950, 951, 952, 953]
def fs6 : List Nat := [954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 968, 969, 971, 972]
def fs7 : List Nat := [973, 1112, 1132, 1135, 1136, 1137, 1138, 1143, 1144, 1146, 1149, 1150, 1151, 1153, 1154, 1155]
def fs8 : List Nat := [1156, 1157, 1210, 1211, 1217, 1218, 1240, 1241, 1244]

def faceChunks : List (List Nat) := [fs0, fs1, fs2, fs3, fs4, fs5, fs6, fs7, fs8]

def ws0 : List (Nat × Nat) := [(5, 845), (6, 837), (287, 837), (426, 839), (427, 839), (428, 846), (429, 848), (430, 840), (431, 837), (432, 841), (433, 851), (434, 852), (435, 845), (436, 860), (437, 878), (440, 874)]
def ws1 : List (Nat × Nat) := [(441, 914), (442, 915), (443, 865), (444, 866), (445, 916), (446, 884), (447, 886), (448, 885), (449, 849), (450, 854), (451, 889), (452, 842), (453, 843), (454, 897), (455, 894), (456, 900)]
def ws2 : List (Nat × Nat) := [(457, 899), (458, 902), (459, 893), (460, 903), (461, 856), (462, 850), (463, 905), (464, 918), (465, 911), (466, 919), (467, 867), (468, 859), (469, 921), (476, 931), (477, 929), (478, 932)]
def ws3 : List (Nat × Nat) := [(479, 923), (480, 913), (481, 934), (482, 871), (485, 945), (486, 940), (487, 946), (488, 942), (489, 949), (490, 948), (491, 917), (492, 925), (493, 952), (562, 1112), (573, 1135), (574, 1136)]
def ws4 : List (Nat × Nat) := [(575, 1137), (578, 1135), (606, 1153), (607, 1150), (608, 1154), (609, 1143), (610, 1132), (611, 1156), (618, 1146), (619, 1138), (620, 1217)]

def witnessChunks : List (List (Nat × Nat)) := [ws0, ws1, ws2, ws3, ws4]

theorem faces_eq : faceChunks.flatten = (lowerEntry 2).1 := by decide +kernel
theorem witnesses_eq : witnessChunks.flatten.map Prod.fst = (lowerEntry 2).2.2 := by decide +kernel
theorem sorted : sortedLt (lowerEntry 2).2.2 = true := by decide +kernel

theorem covered0 : fs0.all (faceCovered (lowerEntry 2).2.2) = true := by decide +kernel
theorem covered1 : fs1.all (faceCovered (lowerEntry 2).2.2) = true := by decide +kernel
theorem covered2 : fs2.all (faceCovered (lowerEntry 2).2.2) = true := by decide +kernel
theorem covered3 : fs3.all (faceCovered (lowerEntry 2).2.2) = true := by decide +kernel
theorem covered4 : fs4.all (faceCovered (lowerEntry 2).2.2) = true := by decide +kernel
theorem covered5 : fs5.all (faceCovered (lowerEntry 2).2.2) = true := by decide +kernel
theorem covered6 : fs6.all (faceCovered (lowerEntry 2).2.2) = true := by decide +kernel
theorem covered7 : fs7.all (faceCovered (lowerEntry 2).2.2) = true := by decide +kernel
theorem covered8 : fs8.all (faceCovered (lowerEntry 2).2.2) = true := by decide +kernel

theorem witness0 : ws0.all (witnessValid (lowerEntry 2).1) = true := by decide +kernel
theorem witness1 : ws1.all (witnessValid (lowerEntry 2).1) = true := by decide +kernel
theorem witness2 : ws2.all (witnessValid (lowerEntry 2).1) = true := by decide +kernel
theorem witness3 : ws3.all (witnessValid (lowerEntry 2).1) = true := by decide +kernel
theorem witness4 : ws4.all (witnessValid (lowerEntry 2).1) = true := by decide +kernel

theorem covered : (lowerEntry 2).1.all (faceCovered (lowerEntry 2).2.2) = true := by
  rw [← faces_eq, List.all_flatten]
  simp only [faceChunks, List.all_cons, List.all_nil, covered0, covered1, covered2, covered3, covered4, covered5, covered6, covered7, covered8, Bool.and_true]

theorem witnesses : witnessChunks.flatten.all (witnessValid (lowerEntry 2).1) = true := by
  rw [List.all_flatten]
  simp only [witnessChunks, List.all_cons, List.all_nil, witness0, witness1, witness2, witness3, witness4, Bool.and_true]

theorem cert : vertsCert (lowerEntry 2) = true :=
  vertsCert_of_witnesses (lowerEntry 2) witnessChunks.flatten witnesses_eq sorted covered witnesses

end ConvexUnfolding.SectionJ.Canonical.Lower2

#print axioms ConvexUnfolding.SectionJ.Canonical.Lower2.cert
