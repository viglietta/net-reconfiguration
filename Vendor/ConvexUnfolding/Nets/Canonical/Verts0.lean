module

public import ConvexUnfolding.Nets.Canonical.VertTools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Vertex-list certificate for lower component 0

Generated from inherited literal face/part tables.
Every membership witness is checked in the kernel; chunk binding and the
generic `vertsCert_of_witnesses` theorem produce the inherited certificate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Lower0

open ConvexUnfolding.SectionI.CanB

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

def fs0 : List Nat := [561, 563, 583, 586, 587, 588, 589, 594, 595, 597, 600, 601, 602, 604, 605, 606]
def fs1 : List Nat := [607, 608, 661, 662, 668, 669, 691, 692, 695, 699, 700, 702, 703, 704, 705, 706]
def fs2 : List Nat := [707, 708, 709, 710, 711, 712, 713, 714, 715, 716, 717, 718, 719, 720, 722, 723]
def fs3 : List Nat := [728, 729, 730, 731, 734, 736, 737, 741, 747, 748, 749, 750, 751, 752, 753, 754]
def fs4 : List Nat := [755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770]
def fs5 : List Nat := [771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786]
def fs6 : List Nat := [787, 788, 789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 801, 802, 803, 804]
def fs7 : List Nat := [805, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822]
def fs8 : List Nat := [823, 824, 825, 826, 827, 828, 831, 832, 834, 835, 836, 975, 995, 998, 999, 1000]
def fs9 : List Nat := [1001, 1006, 1007, 1009, 1012, 1013, 1014, 1016, 1017, 1018, 1019, 1020, 1073, 1074, 1080, 1081]
def fs10 : List Nat := [1103, 1104, 1107, 1111, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124]
def fs11 : List Nat := [1125, 1126, 1127, 1128, 1129, 1130, 1131, 1133, 1134, 1139, 1140, 1141, 1142, 1145, 1147, 1148]
def fs12 : List Nat := [1152, 1158, 1159, 1160, 1161, 1162, 1163, 1164, 1165, 1166, 1167, 1168, 1169, 1170, 1171, 1172]
def fs13 : List Nat := [1173, 1174, 1175, 1176, 1177, 1178, 1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188]
def fs14 : List Nat := [1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204]
def fs15 : List Nat := [1205, 1206, 1207, 1208, 1209, 1212, 1213, 1214, 1215, 1216, 1219, 1220, 1221, 1222, 1223, 1224]
def fs16 : List Nat := [1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 1233, 1234, 1235, 1236, 1237, 1238, 1239, 1242]
def fs17 : List Nat := [1243, 1245, 1246, 1247, 1385, 1387, 1388, 1389, 1390, 1391, 1392, 1393, 1394, 1395, 1396, 1397]
def fs18 : List Nat := [1398, 1399, 1400, 1401, 1402, 1403, 1404, 1405, 1407, 1408, 1413, 1414, 1415, 1416, 1419, 1421]
def fs19 : List Nat := [1422, 1426, 1432, 1433, 1434, 1435, 1436, 1437, 1438, 1439, 1440, 1441, 1442, 1443, 1444, 1445]
def fs20 : List Nat := [1446, 1447, 1448, 1449, 1450, 1451, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461]
def fs21 : List Nat := [1462, 1463, 1464, 1465, 1466, 1467, 1468, 1469, 1470, 1471, 1472, 1473, 1474, 1475, 1476, 1477]
def fs22 : List Nat := [1478, 1479, 1480, 1481, 1482, 1483, 1486, 1487, 1488, 1489, 1490, 1493, 1494, 1495, 1496, 1497]
def fs23 : List Nat := [1498, 1499, 1500, 1501, 1502, 1503, 1504, 1505, 1506, 1507, 1508, 1509, 1510, 1511, 1512, 1513]
def fs24 : List Nat := [1516, 1517, 1519, 1520, 1521, 1522, 1524, 1544, 1547, 1548, 1549, 1550, 1555, 1556, 1558, 1561]
def fs25 : List Nat := [1562, 1563, 1565, 1566, 1567, 1568, 1569, 1622, 1623, 1629, 1630, 1652, 1653, 1656, 1661, 1681]
def fs26 : List Nat := [1684, 1685, 1686, 1687, 1692, 1693, 1695, 1698, 1699, 1700, 1702, 1703, 1704, 1705, 1706, 1759]
def fs27 : List Nat := [1760, 1766, 1767, 1789, 1790, 1793]

def faceChunks : List (List Nat) := [fs0, fs1, fs2, fs3, fs4, fs5, fs6, fs7, fs8, fs9, fs10, fs11, fs12, fs13, fs14, fs15, fs16, fs17, fs18, fs19, fs20, fs21, fs22, fs23, fs24, fs25, fs26, fs27]

def ws0 : List (Nat × Nat) := [(3, 563), (4, 700), (6, 1119), (7, 1393), (286, 561), (287, 561), (288, 561), (289, 699), (290, 563), (301, 586), (302, 587), (303, 588), (306, 586), (334, 604), (335, 601), (336, 605)]
def ws1 : List (Nat × Nat) := [(337, 594), (338, 583), (339, 607), (346, 597), (347, 589), (348, 668), (358, 702), (359, 702), (360, 709), (361, 711), (362, 703), (363, 700), (364, 704), (365, 714), (366, 715), (367, 708)]
def ws2 : List (Nat × Nat) := [(368, 723), (369, 741), (372, 737), (373, 777), (374, 778), (375, 728), (376, 729), (377, 779), (378, 747), (379, 749), (380, 748), (381, 712), (382, 717), (383, 752), (384, 705), (385, 706)]
def ws3 : List (Nat × Nat) := [(386, 760), (387, 757), (388, 763), (389, 762), (390, 765), (391, 756), (392, 766), (393, 719), (394, 713), (395, 768), (396, 781), (397, 774), (398, 782), (399, 730), (400, 722), (401, 784)]
def ws4 : List (Nat × Nat) := [(408, 794), (409, 792), (410, 795), (411, 786), (412, 776), (413, 797), (414, 734), (417, 808), (418, 803), (419, 809), (420, 805), (421, 812), (422, 811), (423, 780), (424, 788), (425, 815)]
def ws5 : List (Nat × Nat) := [(494, 975), (505, 998), (506, 999), (507, 1000), (510, 998), (538, 1016), (539, 1013), (540, 1017), (541, 1006), (542, 995), (543, 1019), (550, 1009), (551, 1001), (552, 1080), (562, 1113), (563, 1113)]
def ws6 : List (Nat × Nat) := [(564, 1120), (565, 1122), (566, 1114), (567, 1111), (568, 1115), (569, 1125), (570, 1126), (571, 1119), (572, 1134), (573, 1152), (576, 1148), (577, 1188), (578, 1189), (579, 1139), (580, 1140), (581, 1190)]
def ws7 : List (Nat × Nat) := [(582, 1158), (583, 1160), (584, 1159), (585, 1123), (586, 1128), (587, 1163), (588, 1116), (589, 1117), (590, 1171), (591, 1168), (592, 1174), (593, 1173), (594, 1176), (595, 1167), (596, 1177), (597, 1130)]
def ws8 : List (Nat × Nat) := [(598, 1124), (599, 1179), (600, 1192), (601, 1185), (602, 1193), (603, 1141), (604, 1133), (605, 1195), (612, 1205), (613, 1203), (614, 1206), (615, 1197), (616, 1187), (617, 1208), (618, 1145), (621, 1219)]
def ws9 : List (Nat × Nat) := [(622, 1214), (623, 1220), (624, 1216), (625, 1223), (626, 1222), (627, 1191), (628, 1199), (629, 1226), (698, 1387), (699, 1387), (700, 1394), (701, 1396), (702, 1388), (703, 1385), (704, 1389), (705, 1399)]
def ws10 : List (Nat × Nat) := [(706, 1400), (707, 1393), (708, 1408), (709, 1426), (712, 1422), (713, 1462), (714, 1463), (715, 1413), (716, 1414), (717, 1464), (718, 1432), (719, 1434), (720, 1433), (721, 1397), (722, 1402), (723, 1437)]
def ws11 : List (Nat × Nat) := [(724, 1390), (725, 1391), (726, 1445), (727, 1442), (728, 1448), (729, 1447), (730, 1450), (731, 1441), (732, 1451), (733, 1404), (734, 1398), (735, 1453), (736, 1466), (737, 1459), (738, 1467), (739, 1415)]
def ws12 : List (Nat × Nat) := [(740, 1407), (741, 1469), (748, 1479), (749, 1477), (750, 1480), (751, 1471), (752, 1461), (753, 1482), (754, 1419), (757, 1493), (758, 1488), (759, 1494), (760, 1490), (761, 1497), (762, 1496), (763, 1465)]
def ws13 : List (Nat × Nat) := [(764, 1473), (765, 1500), (766, 1524), (777, 1547), (778, 1548), (779, 1549), (782, 1547), (810, 1565), (811, 1562), (812, 1566), (813, 1555), (814, 1544), (815, 1568), (822, 1558), (823, 1550), (824, 1629)]
def ws14 : List (Nat × Nat) := [(834, 1661), (845, 1684), (846, 1685), (847, 1686), (850, 1684), (878, 1702), (879, 1699), (880, 1703), (881, 1692), (882, 1681), (883, 1705), (890, 1695), (891, 1687), (892, 1766)]

def witnessChunks : List (List (Nat × Nat)) := [ws0, ws1, ws2, ws3, ws4, ws5, ws6, ws7, ws8, ws9, ws10, ws11, ws12, ws13, ws14]

theorem faces_eq : faceChunks.flatten = (lowerEntry 0).1 := by decide +kernel
theorem witnesses_eq : witnessChunks.flatten.map Prod.fst = (lowerEntry 0).2.2 := by decide +kernel
theorem sorted : sortedLt (lowerEntry 0).2.2 = true := by decide +kernel

theorem covered0 : fs0.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered1 : fs1.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered2 : fs2.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered3 : fs3.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered4 : fs4.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered5 : fs5.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered6 : fs6.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered7 : fs7.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered8 : fs8.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered9 : fs9.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered10 : fs10.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered11 : fs11.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered12 : fs12.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered13 : fs13.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered14 : fs14.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered15 : fs15.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered16 : fs16.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered17 : fs17.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered18 : fs18.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered19 : fs19.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered20 : fs20.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered21 : fs21.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered22 : fs22.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered23 : fs23.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered24 : fs24.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered25 : fs25.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered26 : fs26.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel
theorem covered27 : fs27.all (faceCovered (lowerEntry 0).2.2) = true := by decide +kernel

theorem witness0 : ws0.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness1 : ws1.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness2 : ws2.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness3 : ws3.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness4 : ws4.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness5 : ws5.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness6 : ws6.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness7 : ws7.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness8 : ws8.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness9 : ws9.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness10 : ws10.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness11 : ws11.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness12 : ws12.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness13 : ws13.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel
theorem witness14 : ws14.all (witnessValid (lowerEntry 0).1) = true := by decide +kernel

theorem covered : (lowerEntry 0).1.all (faceCovered (lowerEntry 0).2.2) = true := by
  rw [← faces_eq, List.all_flatten]
  simp only [faceChunks, List.all_cons, List.all_nil, covered0, covered1, covered2, covered3, covered4, covered5, covered6, covered7, covered8, covered9, covered10, covered11, covered12, covered13, covered14, covered15, covered16, covered17, covered18, covered19, covered20, covered21, covered22, covered23, covered24, covered25, covered26, covered27, Bool.and_true]

theorem witnesses : witnessChunks.flatten.all (witnessValid (lowerEntry 0).1) = true := by
  rw [List.all_flatten]
  simp only [witnessChunks, List.all_cons, List.all_nil, witness0, witness1, witness2, witness3, witness4, witness5, witness6, witness7, witness8, witness9, witness10, witness11, witness12, witness13, witness14, Bool.and_true]

theorem cert : vertsCert (lowerEntry 0) = true :=
  vertsCert_of_witnesses (lowerEntry 0) witnessChunks.flatten witnesses_eq sorted covered witnesses

end ConvexUnfolding.SectionJ.Canonical.Lower0

#print axioms ConvexUnfolding.SectionJ.Canonical.Lower0.cert
