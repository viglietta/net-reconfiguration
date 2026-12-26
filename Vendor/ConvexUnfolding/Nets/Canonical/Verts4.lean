module

public import ConvexUnfolding.Nets.Canonical.VertTools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Vertex-list certificate for lower component 4

Generated from inherited literal face/part tables.
Every membership witness is checked in the kernel; chunk binding and the
generic `vertsCert_of_witnesses` theorem produce the inherited certificate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Lower4

open ConvexUnfolding.SectionI.CanB

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

def fs0 : List Nat := [1248, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258, 1259, 1260, 1261, 1262, 1263, 1264]
def fs1 : List Nat := [1265, 1266, 1267, 1268, 1270, 1271, 1276, 1277, 1278, 1279, 1282, 1284, 1285, 1289, 1295, 1296]
def fs2 : List Nat := [1297, 1298, 1299, 1300, 1301, 1302, 1303, 1304, 1305, 1306, 1307, 1308, 1309, 1310, 1311, 1312]
def fs3 : List Nat := [1313, 1314, 1315, 1316, 1317, 1318, 1319, 1320, 1321, 1322, 1323, 1324, 1325, 1326, 1327, 1328]
def fs4 : List Nat := [1329, 1330, 1331, 1332, 1333, 1334, 1335, 1336, 1337, 1338, 1339, 1340, 1341, 1342, 1343, 1344]
def fs5 : List Nat := [1345, 1346, 1349, 1350, 1351, 1352, 1353, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364]
def fs6 : List Nat := [1365, 1366, 1367, 1368, 1369, 1370, 1371, 1372, 1373, 1374, 1375, 1376, 1379, 1380, 1382, 1383]
def fs7 : List Nat := [1384, 1386, 1406, 1409, 1410, 1411, 1412, 1417, 1418, 1420, 1423, 1424, 1425, 1427, 1428, 1429]
def fs8 : List Nat := [1430, 1431, 1484, 1485, 1491, 1492, 1514, 1515, 1518]

def faceChunks : List (List Nat) := [fs0, fs1, fs2, fs3, fs4, fs5, fs6, fs7, fs8]

def ws0 : List (Nat × Nat) := [(7, 1248), (8, 1256), (288, 1248), (630, 1250), (631, 1250), (632, 1257), (633, 1259), (634, 1251), (635, 1248), (636, 1252), (637, 1262), (638, 1263), (639, 1256), (640, 1271), (641, 1289), (644, 1285)]
def ws1 : List (Nat × Nat) := [(645, 1325), (646, 1326), (647, 1276), (648, 1277), (649, 1327), (650, 1295), (651, 1297), (652, 1296), (653, 1260), (654, 1265), (655, 1300), (656, 1253), (657, 1254), (658, 1308), (659, 1305), (660, 1311)]
def ws2 : List (Nat × Nat) := [(661, 1310), (662, 1313), (663, 1304), (664, 1314), (665, 1267), (666, 1261), (667, 1316), (668, 1329), (669, 1322), (670, 1330), (671, 1278), (672, 1270), (673, 1332), (680, 1342), (681, 1340), (682, 1343)]
def ws3 : List (Nat × Nat) := [(683, 1334), (684, 1324), (685, 1345), (686, 1282), (689, 1356), (690, 1351), (691, 1357), (692, 1353), (693, 1360), (694, 1359), (695, 1328), (696, 1336), (697, 1363), (698, 1386), (709, 1409), (710, 1410)]
def ws4 : List (Nat × Nat) := [(711, 1411), (714, 1409), (742, 1427), (743, 1424), (744, 1428), (745, 1417), (746, 1406), (747, 1430), (754, 1420), (755, 1412), (756, 1491)]

def witnessChunks : List (List (Nat × Nat)) := [ws0, ws1, ws2, ws3, ws4]

theorem faces_eq : faceChunks.flatten = (lowerEntry 4).1 := by decide +kernel
theorem witnesses_eq : witnessChunks.flatten.map Prod.fst = (lowerEntry 4).2.2 := by decide +kernel
theorem sorted : sortedLt (lowerEntry 4).2.2 = true := by decide +kernel

theorem covered0 : fs0.all (faceCovered (lowerEntry 4).2.2) = true := by decide +kernel
theorem covered1 : fs1.all (faceCovered (lowerEntry 4).2.2) = true := by decide +kernel
theorem covered2 : fs2.all (faceCovered (lowerEntry 4).2.2) = true := by decide +kernel
theorem covered3 : fs3.all (faceCovered (lowerEntry 4).2.2) = true := by decide +kernel
theorem covered4 : fs4.all (faceCovered (lowerEntry 4).2.2) = true := by decide +kernel
theorem covered5 : fs5.all (faceCovered (lowerEntry 4).2.2) = true := by decide +kernel
theorem covered6 : fs6.all (faceCovered (lowerEntry 4).2.2) = true := by decide +kernel
theorem covered7 : fs7.all (faceCovered (lowerEntry 4).2.2) = true := by decide +kernel
theorem covered8 : fs8.all (faceCovered (lowerEntry 4).2.2) = true := by decide +kernel

theorem witness0 : ws0.all (witnessValid (lowerEntry 4).1) = true := by decide +kernel
theorem witness1 : ws1.all (witnessValid (lowerEntry 4).1) = true := by decide +kernel
theorem witness2 : ws2.all (witnessValid (lowerEntry 4).1) = true := by decide +kernel
theorem witness3 : ws3.all (witnessValid (lowerEntry 4).1) = true := by decide +kernel
theorem witness4 : ws4.all (witnessValid (lowerEntry 4).1) = true := by decide +kernel

theorem covered : (lowerEntry 4).1.all (faceCovered (lowerEntry 4).2.2) = true := by
  rw [← faces_eq, List.all_flatten]
  simp only [faceChunks, List.all_cons, List.all_nil, covered0, covered1, covered2, covered3, covered4, covered5, covered6, covered7, covered8, Bool.and_true]

theorem witnesses : witnessChunks.flatten.all (witnessValid (lowerEntry 4).1) = true := by
  rw [List.all_flatten]
  simp only [witnessChunks, List.all_cons, List.all_nil, witness0, witness1, witness2, witness3, witness4, Bool.and_true]

theorem cert : vertsCert (lowerEntry 4) = true :=
  vertsCert_of_witnesses (lowerEntry 4) witnessChunks.flatten witnesses_eq sorted covered witnesses

end ConvexUnfolding.SectionJ.Canonical.Lower4

#print axioms ConvexUnfolding.SectionJ.Canonical.Lower4.cert
