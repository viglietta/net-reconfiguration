module

public import ConvexUnfolding.Nets.Canonical.VertTools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Vertex-list certificate for lower component 3

Generated from inherited literal face/part tables.
Every membership witness is checked in the kernel; chunk binding and the
generic `vertsCert_of_witnesses` theorem produce the inherited certificate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Lower3

open ConvexUnfolding.SectionI.CanB

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

def fs0 : List Nat := [838, 858, 861, 862, 863, 864, 869, 870, 872, 875, 876, 877, 879, 880, 881, 882]
def fs1 : List Nat := [883, 936, 937, 943, 944, 966, 967, 970, 974, 976, 977, 978, 979, 980, 981, 982]
def fs2 : List Nat := [983, 984, 985, 986, 987, 988, 989, 990, 991, 992, 993, 994, 996, 997, 1002, 1003]
def fs3 : List Nat := [1004, 1005, 1008, 1010, 1011, 1015, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030]
def fs4 : List Nat := [1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046]
def fs5 : List Nat := [1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062]
def fs6 : List Nat := [1063, 1064, 1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1075, 1076, 1077, 1078, 1079, 1082]
def fs7 : List Nat := [1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098]
def fs8 : List Nat := [1099, 1100, 1101, 1102, 1105, 1106, 1108, 1109, 1110]

def faceChunks : List (List Nat) := [fs0, fs1, fs2, fs3, fs4, fs5, fs6, fs7, fs8]

def ws0 : List (Nat × Nat) := [(4, 982), (5, 838), (287, 838), (426, 838), (437, 861), (438, 862), (439, 863), (442, 861), (470, 879), (471, 876), (472, 880), (473, 869), (474, 858), (475, 882), (482, 872), (483, 864)]
def ws1 : List (Nat × Nat) := [(484, 943), (494, 976), (495, 976), (496, 983), (497, 985), (498, 977), (499, 974), (500, 978), (501, 988), (502, 989), (503, 982), (504, 997), (505, 1015), (508, 1011), (509, 1051), (510, 1052)]
def ws2 : List (Nat × Nat) := [(511, 1002), (512, 1003), (513, 1053), (514, 1021), (515, 1023), (516, 1022), (517, 986), (518, 991), (519, 1026), (520, 979), (521, 980), (522, 1034), (523, 1031), (524, 1037), (525, 1036), (526, 1039)]
def ws3 : List (Nat × Nat) := [(527, 1030), (528, 1040), (529, 993), (530, 987), (531, 1042), (532, 1055), (533, 1048), (534, 1056), (535, 1004), (536, 996), (537, 1058), (544, 1068), (545, 1066), (546, 1069), (547, 1060), (548, 1050)]
def ws4 : List (Nat × Nat) := [(549, 1071), (550, 1008), (553, 1082), (554, 1077), (555, 1083), (556, 1079), (557, 1086), (558, 1085), (559, 1054), (560, 1062), (561, 1089)]

def witnessChunks : List (List (Nat × Nat)) := [ws0, ws1, ws2, ws3, ws4]

theorem faces_eq : faceChunks.flatten = (lowerEntry 3).1 := by decide +kernel
theorem witnesses_eq : witnessChunks.flatten.map Prod.fst = (lowerEntry 3).2.2 := by decide +kernel
theorem sorted : sortedLt (lowerEntry 3).2.2 = true := by decide +kernel

theorem covered0 : fs0.all (faceCovered (lowerEntry 3).2.2) = true := by decide +kernel
theorem covered1 : fs1.all (faceCovered (lowerEntry 3).2.2) = true := by decide +kernel
theorem covered2 : fs2.all (faceCovered (lowerEntry 3).2.2) = true := by decide +kernel
theorem covered3 : fs3.all (faceCovered (lowerEntry 3).2.2) = true := by decide +kernel
theorem covered4 : fs4.all (faceCovered (lowerEntry 3).2.2) = true := by decide +kernel
theorem covered5 : fs5.all (faceCovered (lowerEntry 3).2.2) = true := by decide +kernel
theorem covered6 : fs6.all (faceCovered (lowerEntry 3).2.2) = true := by decide +kernel
theorem covered7 : fs7.all (faceCovered (lowerEntry 3).2.2) = true := by decide +kernel
theorem covered8 : fs8.all (faceCovered (lowerEntry 3).2.2) = true := by decide +kernel

theorem witness0 : ws0.all (witnessValid (lowerEntry 3).1) = true := by decide +kernel
theorem witness1 : ws1.all (witnessValid (lowerEntry 3).1) = true := by decide +kernel
theorem witness2 : ws2.all (witnessValid (lowerEntry 3).1) = true := by decide +kernel
theorem witness3 : ws3.all (witnessValid (lowerEntry 3).1) = true := by decide +kernel
theorem witness4 : ws4.all (witnessValid (lowerEntry 3).1) = true := by decide +kernel

theorem covered : (lowerEntry 3).1.all (faceCovered (lowerEntry 3).2.2) = true := by
  rw [← faces_eq, List.all_flatten]
  simp only [faceChunks, List.all_cons, List.all_nil, covered0, covered1, covered2, covered3, covered4, covered5, covered6, covered7, covered8, Bool.and_true]

theorem witnesses : witnessChunks.flatten.all (witnessValid (lowerEntry 3).1) = true := by
  rw [List.all_flatten]
  simp only [witnessChunks, List.all_cons, List.all_nil, witness0, witness1, witness2, witness3, witness4, Bool.and_true]

theorem cert : vertsCert (lowerEntry 3) = true :=
  vertsCert_of_witnesses (lowerEntry 3) witnessChunks.flatten witnesses_eq sorted covered witnesses

end ConvexUnfolding.SectionJ.Canonical.Lower3

#print axioms ConvexUnfolding.SectionJ.Canonical.Lower3.cert
