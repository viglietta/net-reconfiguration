module

public import ConvexUnfolding.Nets.Canonical.WRecordBinding
public import ConvexUnfolding.Nets.PropW.IdentCore

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The W recurrence uses retained canonical hinges

The corner ids agree exactly on each inherited tree edge, and the two third
vertices have opposite orientations in the tabulated layout. The edge belongs
to the actual canonical mask after relabelling by the input's source count.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatBind ConvexUnfolding.SectionI.PropW.IdentCore
open ConvexUnfolding.MaskAdapter ConvexUnfolding.BinaryTarget

noncomputable section

def wListedHinge (fc : Nat → Tri3) (listed : Nat → Nat × Nat × Nat) (n root : Nat)
    (index : Nat → Nat) (s : Step) : Bool :=
  let g := sG s
  let f := sF s
  if g=f then decide (g=root ∧ sKa s=0 ∧ sKb s=1)
  else
    let h := index g
    let q := listed h
    let x := cpt fc g (sKa s)
    let y := cpt fc g (sKb s)
    let tip := cpt fc g (sKc s)
    let other := cpt fc f (3-sFa s-sFb s)
    decide (h<n ∧ ((q.1=g ∧ q.2.1=f) ∨ (q.1=f ∧ q.2.1=g)) ∧
      sKa s<3 ∧ sKb s<3 ∧ sKa s≠sKb s ∧ sFa s<3 ∧ sFb s<3 ∧ sFa s≠sFb s ∧
      cid fc g (sKa s)=cid fc f (sFa s) ∧ cid fc g (sKb s)=cid fc f (sFb s) ∧
      orient x y tip*orient x y other<0)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def wHingeMapA : List (List Nat) := [
  [1, 3, 4, 5, 6, 350, 7, 40, 34, 36, 35, 41, 298, 37, 32, 39, 42, 33, 38, 43, 75, 76, 314, 341, 327, 78, 77, 282, 280, 281, 283, 284, 289, 347, 285, 286, 348, 287, 288, 304, 306, 291, 305, 293, 292, 294, 290, 353, 307, 296, 295, 297, 299, 300, 301, 302, 303, 308, 309, 322, 311, 310, 315, 323],
  [316, 317, 318, 319, 320, 312, 321, 324, 313, 325, 326, 328, 330, 329, 360, 359, 362, 363, 331, 332, 333, 334, 345, 335, 336, 365, 337, 338, 368, 339, 370, 340, 344, 343, 342, 366, 346, 349, 351, 352, 354, 355, 356, 357, 358, 361, 364, 367, 369, 2, 269, 44, 112, 148, 10, 9, 11, 12, 13, 14, 441, 15, 121, 115],
  [117, 116, 122, 389, 118, 113, 120, 123, 114, 119, 124, 79, 80, 405, 432, 418, 82, 81, 373, 371, 372, 374, 375, 380, 438, 376, 377, 439, 378, 379, 395, 397, 382, 396, 384, 383, 385, 381, 444, 398, 387, 386, 388, 390, 391, 392, 393, 394, 399, 400, 413, 402, 401, 406, 414, 407, 408, 409, 410, 411, 403, 412, 415, 404],
  [416, 417, 419, 421, 420, 451, 450, 453, 454, 422, 423, 424, 425, 436, 426, 427, 456, 428, 429, 459, 430, 461, 431, 435, 434, 433, 457, 437, 440, 442, 443, 445, 446, 447, 448, 449, 452, 455, 458, 460, 8, 17, 16, 149, 186, 0, 215, 19, 270, 271, 272, 273, 544, 274, 18, 210, 211, 212, 213, 214, 487, 217, 218, 219],
  [220, 216, 221, 20, 21, 22, 23, 24, 519, 26, 501, 535, 514, 28, 25, 554, 27, 562, 469, 462, 515, 521, 466, 464, 463, 553, 465, 468, 467, 470, 471, 476, 541, 472, 473, 542, 474, 475, 491, 493, 484, 492, 480, 479, 481, 477, 547, 478, 483, 482, 486, 485, 494, 488, 489, 490, 495, 496, 509, 498, 497, 502, 510, 503],
  [504, 505, 506, 507, 499, 508, 511, 500, 512, 513, 516, 518, 517, 558, 557, 560, 561, 522, 520, 523, 524, 525, 526, 539, 528, 527, 529, 530, 565, 531, 532, 568, 533, 570, 534, 538, 537, 536, 566, 540, 543, 545, 546, 548, 549, 550, 551, 552, 555, 556, 559, 563, 564, 567, 569, 209, 31, 275, 276, 277, 278, 653, 279, 230],
  [224, 226, 225, 231, 594, 227, 222, 229, 232, 223, 228, 233, 45, 46, 47, 48, 49, 628, 51, 610, 644, 623, 53, 50, 663, 52, 671, 578, 571, 624, 630, 575, 573, 572, 662, 574, 577, 576, 579, 580, 585, 650, 581, 582, 651, 583, 584, 600, 602, 587, 601, 589, 588, 590, 586, 656, 603, 592, 591, 593, 595, 596, 597, 598],
  [599, 604, 605, 618, 607, 606, 611, 619, 612, 613, 614, 615, 616, 608, 617, 620, 609, 621, 622, 625, 627, 626, 667, 666, 669, 670, 631, 629, 632, 633, 634, 635, 648, 637, 636, 638, 639, 674, 640, 641, 677, 642, 679, 643, 647, 646, 645, 675, 649, 652, 654, 655, 657, 658, 659, 660, 661, 664, 665, 668, 672, 673, 676, 678],
  [697, 90, 54, 683, 684, 685, 686, 849, 687, 29, 85, 86, 87, 88, 89, 792, 92, 93, 94, 95, 91, 96, 56, 57, 58, 59, 60, 824, 62, 806, 840, 819, 64, 61, 859, 63, 867, 774, 767, 820, 826, 771, 769, 768, 858, 770, 773, 772, 775, 776, 781, 846, 777, 778, 847, 779, 780, 796, 798, 789, 797, 785, 784, 786],
  [782, 852, 783, 788, 787, 791, 790, 799, 793, 794, 795, 800, 801, 814, 803, 802, 807, 815, 808, 809, 810, 811, 812, 804, 813, 816, 805, 817, 818, 821, 823, 822, 863, 862, 865, 866, 827, 825, 828, 829, 830, 831, 844, 833, 832, 834, 835, 870, 836, 837, 873, 838, 875, 839, 843, 842, 841, 871, 845, 848, 850, 851, 853, 854],
  [855, 856, 857, 860, 861, 864, 868, 869, 872, 874, 682, 703, 83, 97, 98, 99, 100, 958, 101, 680, 698, 699, 700, 701, 702, 901, 705, 706, 707, 708, 704, 709, 688, 689, 690, 691, 692, 933, 694, 915, 949, 928, 696, 693, 968, 695, 976, 883, 876, 929, 935, 880, 878, 877, 967, 879, 882, 881, 884, 885, 890, 955, 886, 887],
  [956, 888, 889, 905, 907, 898, 906, 894, 893, 895, 891, 961, 892, 897, 896, 900, 899, 908, 902, 903, 904, 909, 910, 923, 912, 911, 916, 924, 917, 918, 919, 920, 921, 913, 922, 925, 914, 926, 927, 930, 932, 931, 972, 971, 974, 975, 936, 934, 937, 938, 939, 940, 953, 942, 941, 943, 944, 979, 945, 946, 982, 947, 984, 948],
  [952, 951, 950, 980, 954, 957, 959, 960, 962, 963, 964, 965, 966, 969, 970, 973, 977, 978, 981, 983, 157, 125, 710, 711, 712, 713, 1067, 714, 111, 152, 153, 154, 155, 156, 1010, 159, 160, 161, 162, 158, 163, 126, 127, 128, 129, 130, 1042, 132, 1024, 1058, 1037, 134, 131, 1077, 133, 1085, 992, 985, 1038, 1044, 989, 987, 986, 1076],
  [988, 991, 990, 993, 994, 999, 1064, 995, 996, 1065, 997, 998, 1014, 1016, 1007, 1015, 1003, 1002, 1004, 1000, 1070, 1001, 1006, 1005, 1009, 1008, 1017, 1011, 1012, 1013, 1018, 1019, 1032, 1021, 1020, 1025, 1033, 1026, 1027, 1028, 1029, 1030, 1022, 1031, 1034, 1023, 1035, 1036, 1039, 1041, 1040, 1081, 1080, 1083, 1084, 1045, 1043, 1046, 1047, 1048, 1049, 1062, 1051, 1050],
  [1052, 1053, 1088, 1054, 1055, 1091, 1056, 1093, 1057, 1061, 1060, 1059, 1089, 1063, 1066, 1068, 1069, 1071, 1072, 1073, 1074, 1075, 1078, 1079, 1082, 1086, 1087, 1090, 1092, 140, 84, 715, 716, 717, 718, 1176, 719, 74, 135, 136, 137, 138, 139, 1119, 142, 143, 144, 145, 141, 146, 102, 103, 104, 105, 106, 1151, 108, 1133, 1167, 1146, 110, 107, 1186, 109],
  [1194, 1101, 1094, 1147, 1153, 1098, 1096, 1095, 1185, 1097, 1100, 1099, 1102, 1103, 1108, 1173, 1104, 1105, 1174, 1106, 1107, 1123, 1125, 1116, 1124, 1112, 1111, 1113, 1109, 1179, 1110, 1115, 1114, 1118, 1117, 1126, 1120, 1121, 1122, 1127, 1128, 1141, 1130, 1129, 1134, 1142, 1135, 1136, 1137, 1138, 1139, 1131, 1140, 1143, 1132, 1144, 1145, 1148, 1150, 1149, 1190, 1189, 1192, 1193],
  [1154, 1152, 1155, 1156, 1157, 1158, 1171, 1160, 1159, 1161, 1162, 1197, 1163, 1164, 1200, 1165, 1202, 1166, 1170, 1169, 1168, 1198, 1172, 1175, 1177, 1178, 1180, 1181, 1182, 1183, 1184, 1187, 1188, 1191, 1195, 1196, 1199, 1201, 731, 150, 720, 721, 722, 723, 1285, 724, 151, 726, 727, 728, 729, 730, 1228, 733, 734, 735, 736, 732, 737, 164, 165, 166, 167, 168],
  [1260, 170, 1242, 1276, 1255, 172, 169, 1295, 171, 1303, 1210, 1203, 1256, 1262, 1207, 1205, 1204, 1294, 1206, 1209, 1208, 1211, 1212, 1217, 1282, 1213, 1214, 1283, 1215, 1216, 1232, 1234, 1225, 1233, 1221, 1220, 1222, 1218, 1288, 1219, 1224, 1223, 1227, 1226, 1235, 1229, 1230, 1231, 1236, 1237, 1250, 1239, 1238, 1243, 1251, 1244, 1245, 1246, 1247, 1248, 1240, 1249, 1252, 1241],
  [1253, 1254, 1257, 1259, 1258, 1299, 1298, 1301, 1302, 1263, 1261, 1264, 1265, 1266, 1267, 1280, 1269, 1268, 1270, 1271, 1306, 1272, 1273, 1309, 1274, 1311, 1275, 1279, 1278, 1277, 1307, 1281, 1284, 1286, 1287, 1289, 1290, 1291, 1292, 1293, 1296, 1297, 1300, 1304, 1305, 1308, 1310, 193, 234, 738, 739, 740, 741, 1394, 742, 185, 188, 189, 190, 191, 192, 1337, 195, 196],
  [197, 198, 194, 199, 236, 237, 238, 239, 240, 1369, 242, 1351, 1385, 1364, 244, 241, 1404, 243, 1412, 1319, 1312, 1365, 1371, 1316, 1314, 1313, 1403, 1315, 1318, 1317, 1320, 1321, 1326, 1391, 1322, 1323, 1392, 1324, 1325, 1341, 1343, 1334, 1342, 1330, 1329, 1331, 1327, 1397, 1328, 1333, 1332, 1336, 1335, 1344, 1338, 1339, 1340, 1345, 1346, 1359, 1348, 1347, 1352, 1360],
  [1353, 1354, 1355, 1356, 1357, 1349, 1358, 1361, 1350, 1362, 1363, 1366, 1368, 1367, 1408, 1407, 1410, 1411, 1372, 1370, 1373, 1374, 1375, 1376, 1389, 1378, 1377, 1379, 1380, 1415, 1381, 1382, 1418, 1383, 1420, 1384, 1388, 1387, 1386, 1416, 1390, 1393, 1395, 1396, 1398, 1399, 1400, 1401, 1402, 1405, 1406, 1409, 1413, 1414, 1417, 1419, 178, 187, 743, 744, 745, 746, 1503, 747],
  [147, 173, 174, 175, 176, 177, 1446, 180, 181, 182, 183, 179, 184, 200, 201, 202, 203, 204, 1478, 206, 1460, 1494, 1473, 208, 205, 1513, 207, 1521, 1428, 1421, 1474, 1480, 1425, 1423, 1422, 1512, 1424, 1427, 1426, 1429, 1430, 1435, 1500, 1431, 1432, 1501, 1433, 1434, 1450, 1452, 1443, 1451, 1439, 1438, 1440, 1436, 1506, 1437, 1442, 1441, 1445, 1444, 1453, 1447],
  [1448, 1449, 1454, 1455, 1468, 1457, 1456, 1461, 1469, 1462, 1463, 1464, 1465, 1466, 1458, 1467, 1470, 1459, 1471, 1472, 1475, 1477, 1476, 1517, 1516, 1519, 1520, 1481, 1479, 1482, 1483, 1484, 1485, 1498, 1487, 1486, 1488, 1489, 1524, 1490, 1491, 1527, 1492, 1529, 1493, 1497, 1496, 1495, 1525, 1499, 1502, 1504, 1505, 1507, 1508, 1509, 1510, 1511, 1514, 1515, 1518, 1522, 1523, 1526],
  [1528, 681, 235, 725, 757, 758, 759, 760, 1612, 761, 253, 247, 249, 248, 254, 1553, 250, 245, 252, 255, 246, 251, 256, 748, 749, 750, 751, 752, 1587, 754, 1569, 1603, 1582, 756, 753, 1622, 755, 1630, 1537, 1530, 1583, 1589, 1534, 1532, 1531, 1621, 1533, 1536, 1535, 1538, 1539, 1544, 1609, 1540, 1541, 1610, 1542, 1543, 1559, 1561, 1546, 1560, 1548, 1547],
  [1549, 1545, 1615, 1562, 1551, 1550, 1552, 1554, 1555, 1556, 1557, 1558, 1563, 1564, 1577, 1566, 1565, 1570, 1578, 1571, 1572, 1573, 1574, 1575, 1567, 1576, 1579, 1568, 1580, 1581, 1584, 1586, 1585, 1626, 1625, 1628, 1629, 1590, 1588, 1591, 1592, 1593, 1594, 1607, 1596, 1595, 1597, 1598, 1633, 1599, 1600, 1636, 1601, 1638, 1602, 1606, 1605, 1604, 1634, 1608, 1611, 1613, 1614, 1616],
  [1617, 1618, 1619, 1620, 1623, 1624, 1627, 1631, 1632, 1635, 1637, 262, 55, 762, 763, 764, 765, 1721, 766, 30, 257, 258, 259, 260, 261, 1664, 264, 265, 266, 267, 263, 268, 65, 66, 67, 68, 69, 1696, 71, 1678, 1712, 1691, 73, 70, 1731, 72, 1739, 1646, 1639, 1692, 1698, 1643, 1641, 1640, 1730, 1642, 1645, 1644, 1647, 1648, 1653, 1718, 1649, 1650],
  [1719, 1651, 1652, 1668, 1670, 1661, 1669, 1657, 1656, 1658, 1654, 1724, 1655, 1660, 1659, 1663, 1662, 1671, 1665, 1666, 1667, 1672, 1673, 1686, 1675, 1674, 1679, 1687, 1680, 1681, 1682, 1683, 1684, 1676, 1685, 1688, 1677, 1689, 1690, 1693, 1695, 1694, 1735, 1734, 1737, 1738, 1699, 1697, 1700, 1701, 1702, 1703, 1716, 1705, 1704, 1706, 1707, 1742, 1708, 1709, 1745, 1710, 1747, 1711],
  [1715, 1714, 1713, 1743, 1717, 1720, 1722, 1723, 1725, 1726, 1727, 1728, 1729, 1732, 1733, 1736, 1740, 1741, 1744, 1746, 0, 1748]]

def wHingeCheckA := wListedHinge fcA hsA 1749 1748 (lk 0 wHingeMapA)
private theorem w_hinge_A_0 : (trA.getD 0 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_1 : (trA.getD 1 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_2 : (trA.getD 2 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_3 : (trA.getD 3 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_4 : (trA.getD 4 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_5 : (trA.getD 5 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_6 : (trA.getD 6 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_7 : (trA.getD 7 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_8 : (trA.getD 8 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_9 : (trA.getD 9 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_10 : (trA.getD 10 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_11 : (trA.getD 11 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_12 : (trA.getD 12 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_13 : (trA.getD 13 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_14 : (trA.getD 14 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_15 : (trA.getD 15 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_16 : (trA.getD 16 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_17 : (trA.getD 17 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_18 : (trA.getD 18 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_19 : (trA.getD 19 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_20 : (trA.getD 20 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_21 : (trA.getD 21 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_22 : (trA.getD 22 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_23 : (trA.getD 23 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_24 : (trA.getD 24 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_25 : (trA.getD 25 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_26 : (trA.getD 26 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel
private theorem w_hinge_A_27 : (trA.getD 27 []).all (fun c => wHingeCheckA (decStep c))=true := by decide +kernel

theorem w_hinge_A (s : Step) (hs : s∈stepsA) : wHingeCheckA s=true := by
  have ht : trA.all (fun xs => xs.all (fun c => wHingeCheckA (decStep c)))=true := by
    change (trA.getD 0 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 1 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 2 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 3 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 4 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 5 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 6 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 7 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 8 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 9 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 10 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 11 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 12 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 13 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 14 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 15 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 16 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 17 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 18 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 19 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 20 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 21 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 22 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 23 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 24 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 25 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 26 []).all (fun c => wHingeCheckA (decStep c)) && ((trA.getD 27 []).all (fun c => wHingeCheckA (decStep c)) && (true))))))))))))))))))))))))))))=true
    rw [w_hinge_A_0, w_hinge_A_1, w_hinge_A_2, w_hinge_A_3, w_hinge_A_4, w_hinge_A_5, w_hinge_A_6, w_hinge_A_7, w_hinge_A_8, w_hinge_A_9, w_hinge_A_10, w_hinge_A_11, w_hinge_A_12, w_hinge_A_13, w_hinge_A_14, w_hinge_A_15, w_hinge_A_16, w_hinge_A_17, w_hinge_A_18, w_hinge_A_19, w_hinge_A_20, w_hinge_A_21, w_hinge_A_22, w_hinge_A_23, w_hinge_A_24, w_hinge_A_25, w_hinge_A_26, w_hinge_A_27]
    rfl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
  obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp hc
  exact List.all_eq_true.mp (List.all_eq_true.mp ht b hb) c hm

def wHingeMapB : List (List Nat) := [
  [0, 2, 3, 4, 18, 6, 5, 26, 28, 17, 20, 14, 12, 25, 13, 16, 15, 21, 19, 23, 22, 24, 27, 29, 0, 1, 7, 8, 9, 36, 11, 10, 44, 46, 35, 38, 32, 30, 43, 31, 34, 33, 39, 37, 41, 40, 42, 45, 47]]

def wHingeCheckB := wListedHinge fcB hsB 48 24 (lk 0 wHingeMapB)
private theorem w_hinge_B_0 : (trB.getD 0 []).all (fun c => wHingeCheckB (decStep c))=true := by decide +kernel

theorem w_hinge_B (s : Step) (hs : s∈stepsB) : wHingeCheckB s=true := by
  have ht : trB.all (fun xs => xs.all (fun c => wHingeCheckB (decStep c)))=true := by
    change (trB.getD 0 []).all (fun c => wHingeCheckB (decStep c)) && (true)=true
    rw [w_hinge_B_0]
    rfl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
  obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp hc
  exact List.all_eq_true.mp (List.all_eq_true.mp ht b hb) c hm

theorem w_hinge_pair (fc : Nat → Tri3) (loc : Nat → Nat) (listed : Nat → Nat × Nat × Nat)
    (n root : Nat) (idx : Nat → Nat) (s : Step) (hc : wListedHinge fc listed n root idx s=true)
    (hgf : sG s≠sF s) (hr : ∀ h, h<n →
      (loc (listed h).1,loc (listed h).2.1)∈Ext.localPairs CanB.e0 ∨
      (loc (listed h).2.1,loc (listed h).1)∈Ext.localPairs CanB.e0) :
    (loc (sG s),loc (sF s))∈Ext.localPairs CanB.e0 ∨
      (loc (sF s),loc (sG s))∈Ext.localPairs CanB.e0 := by
  simp only [wListedHinge,hgf,ite_false,decide_eq_true_eq] at hc
  have ht := hr _ hc.1
  rcases hc.2.1 with ⟨h0,h1⟩|⟨h0,h1⟩
  · rwa [h0,h1] at ht
  · rw [h0,h1] at ht
    exact ht.symm

/-- Every non-root A step is retained in the literal full-face numbering of this input. -/
theorem w_retained_a (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (s : Step) (hs : s∈stepsA) (hn : sG s≠sF s) :
    let re := fun g => Ext.phiN (srcN x) (locA g)
    (re (sG s),re (sF s))∈Ext.retainedPairs (srcN x) CanB.e0 ∨
      (re (sF s),re (sG s))∈Ext.retainedPairs (srcN x) CanB.e0 := by
  intro re
  have h := w_hinge_pair fcA locA hsA 1749 1748 _ s (w_hinge_A s hs) hn hingesA_retained
  rw [Ext.retainedPairs_local _ (LocalComb.srcN_pos x src hx)]
  rcases h with h|h
  · exact Or.inl (List.mem_map.mpr ⟨_,h,rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨_,h,rfl⟩)

theorem w_retained_b (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (s : Step) (hs : s∈stepsB) (hn : sG s≠sF s) :
    let re := fun g => Ext.phiN (srcN x) (locB g)
    (re (sG s),re (sF s))∈Ext.retainedPairs (srcN x) CanB.e0 ∨
      (re (sF s),re (sG s))∈Ext.retainedPairs (srcN x) CanB.e0 := by
  intro re
  have h := w_hinge_pair fcB locB hsB 48 24 _ s (w_hinge_B s hs) hn hingesB_retained
  rw [Ext.retainedPairs_local _ (LocalComb.srcN_pos x src hx)]
  rcases h with h|h
  · exact Or.inl (List.mem_map.mpr ⟨_,h,rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨_,h,rfl⟩)

/-- A retained pair in a canonical part is adjacent in its actual checker mesh. -/
theorem w_retained_adjacent (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (part : List Nat) (a b : Nat) (ha : a∈part) (hb : b∈part)
    (hq : (a,b)∈Ext.retainedPairs (srcN x) CanB.e0) :
    let A := canonicalA x part
    let V := bodyView x A (canonicalG x)
    Adjacent V.1 V.2 (A.idxOf (Ext.actIdx (srcN x) a)) (A.idxOf (Ext.actIdx (srcN x) b)) := by
  intro A V
  let N := srcN x
  obtain ⟨h0,h1,ell,he,hp⟩ := BodyView.retained_label N (LocalComb.srcN_pos x src hx) CanB.e0 (a,b) hq
  obtain ⟨E,heM,hpair⟩ := BodyView.body_edge_of_label Ext.coeffHeight x src hx _ (Labels.mesh_from_data x src hx)
    (a,b) ell he h0 h1 hp
  have hc := (TreeCert.unord_eq_iff _ _).mp hpair
  have hret : canonicalG x E=true := by
    apply List.any_eq_true.mpr
    refine ⟨(a,b),hq,?_⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    rcases hc with ⟨h0,h1⟩|⟨h0,h1⟩
    · exact Or.inl ⟨h0.symm,h1.symm⟩
    · exact Or.inr ⟨h1.symm,h0.symm⟩
  rcases hc with ⟨he0,he1⟩|⟨he0,he1⟩
  all_goals dsimp only at he0 he1
  · have hh := ViewValid.adjacent_view (Labels.mesh x) A (canonicalG x) E heM
      (by rw [he0]; exact canonical_face_mem x part a ha) (by rw [he1]; exact canonical_face_mem x part b hb) hret
    rwa [he0,he1] at hh
  · have hh := ViewValid.adjacent_view (Labels.mesh x) A (canonicalG x) E heM
      (by rw [he0]; exact canonical_face_mem x part b hb) (by rw [he1]; exact canonical_face_mem x part a ha) hret
    rw [he0,he1] at hh
    exact ViewValid.adjacent_symm' _ _ _ _ hh

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_retained_a
#print axioms ConvexUnfolding.SectionJ.Canonical.w_retained_b
#print axioms ConvexUnfolding.SectionJ.Canonical.w_retained_adjacent
