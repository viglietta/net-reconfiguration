module

public import ConvexUnfolding.Nets.Canonical.VertTools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Vertex-list certificate for lower component 5

Generated from inherited literal face/part tables.
Every membership witness is checked in the kernel; chunk binding and the
generic `vertsCert_of_witnesses` theorem produce the inherited certificate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Lower5

open ConvexUnfolding.SectionI.CanB

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

def fs0 : List Nat := [1249, 1269, 1272, 1273, 1274, 1275, 1280, 1281, 1283, 1286, 1287, 1288, 1290, 1291, 1292, 1293]
def fs1 : List Nat := [1294, 1347, 1348, 1354, 1355, 1377, 1378, 1381, 1523, 1525, 1526, 1527, 1528, 1529, 1530, 1531]
def fs2 : List Nat := [1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1545, 1546, 1551, 1552]
def fs3 : List Nat := [1553, 1554, 1557, 1559, 1560, 1564, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579]
def fs4 : List Nat := [1580, 1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595]
def fs5 : List Nat := [1596, 1597, 1598, 1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611]
def fs6 : List Nat := [1612, 1613, 1614, 1615, 1616, 1617, 1618, 1619, 1620, 1621, 1624, 1625, 1626, 1627, 1628, 1631]
def fs7 : List Nat := [1632, 1633, 1634, 1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647]
def fs8 : List Nat := [1648, 1649, 1650, 1651, 1654, 1655, 1657, 1658, 1659, 1660, 1662, 1663, 1664, 1665, 1666, 1667]
def fs9 : List Nat := [1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1682, 1683, 1688]
def fs10 : List Nat := [1689, 1690, 1691, 1694, 1696, 1697, 1701, 1707, 1708, 1709, 1710, 1711, 1712, 1713, 1714, 1715]
def fs11 : List Nat := [1716, 1717, 1718, 1719, 1720, 1721, 1722, 1723, 1724, 1725, 1726, 1727, 1728, 1729, 1730, 1731]
def fs12 : List Nat := [1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1745, 1746, 1747]
def fs13 : List Nat := [1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1761, 1762, 1763, 1764, 1765]
def fs14 : List Nat := [1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777, 1778, 1779, 1780, 1781, 1782, 1783]
def fs15 : List Nat := [1784, 1785, 1786, 1787, 1788, 1791, 1792, 1794, 1795, 1796]

def faceChunks : List (List Nat) := [fs0, fs1, fs2, fs3, fs4, fs5, fs6, fs7, fs8, fs9, fs10, fs11, fs12, fs13, fs14, fs15]

def ws0 : List (Nat × Nat) := [(3, 1668), (8, 1249), (288, 1249), (289, 1523), (630, 1249), (641, 1272), (642, 1273), (643, 1274), (646, 1272), (674, 1290), (675, 1287), (676, 1291), (677, 1280), (678, 1269), (679, 1293), (686, 1283)]
def ws1 : List (Nat × Nat) := [(687, 1275), (688, 1354), (766, 1525), (767, 1525), (768, 1532), (769, 1534), (770, 1526), (771, 1523), (772, 1527), (773, 1537), (774, 1538), (775, 1531), (776, 1546), (777, 1564), (780, 1560), (781, 1600)]
def ws2 : List (Nat × Nat) := [(782, 1601), (783, 1551), (784, 1552), (785, 1602), (786, 1570), (787, 1572), (788, 1571), (789, 1535), (790, 1540), (791, 1575), (792, 1528), (793, 1529), (794, 1583), (795, 1580), (796, 1586), (797, 1585)]
def ws3 : List (Nat × Nat) := [(798, 1588), (799, 1579), (800, 1589), (801, 1542), (802, 1536), (803, 1591), (804, 1604), (805, 1597), (806, 1605), (807, 1553), (808, 1545), (809, 1607), (816, 1617), (817, 1615), (818, 1618), (819, 1609)]
def ws4 : List (Nat × Nat) := [(820, 1599), (821, 1620), (822, 1557), (825, 1631), (826, 1626), (827, 1632), (828, 1628), (829, 1635), (830, 1634), (831, 1603), (832, 1611), (833, 1638), (834, 1662), (835, 1662), (836, 1669), (837, 1671)]
def ws5 : List (Nat × Nat) := [(838, 1663), (839, 1660), (840, 1664), (841, 1674), (842, 1675), (843, 1668), (844, 1683), (845, 1701), (848, 1697), (849, 1737), (850, 1738), (851, 1688), (852, 1689), (853, 1739), (854, 1707), (855, 1709)]
def ws6 : List (Nat × Nat) := [(856, 1708), (857, 1672), (858, 1677), (859, 1712), (860, 1665), (861, 1666), (862, 1720), (863, 1717), (864, 1723), (865, 1722), (866, 1725), (867, 1716), (868, 1726), (869, 1679), (870, 1673), (871, 1728)]
def ws7 : List (Nat × Nat) := [(872, 1741), (873, 1734), (874, 1742), (875, 1690), (876, 1682), (877, 1744), (884, 1754), (885, 1752), (886, 1755), (887, 1746), (888, 1736), (889, 1757), (890, 1694), (893, 1768), (894, 1763), (895, 1769)]
def ws8 : List (Nat × Nat) := [(896, 1765), (897, 1772), (898, 1771), (899, 1740), (900, 1748), (901, 1775)]

def witnessChunks : List (List (Nat × Nat)) := [ws0, ws1, ws2, ws3, ws4, ws5, ws6, ws7, ws8]

theorem faces_eq : faceChunks.flatten = (lowerEntry 5).1 := by decide +kernel
theorem witnesses_eq : witnessChunks.flatten.map Prod.fst = (lowerEntry 5).2.2 := by decide +kernel
theorem sorted : sortedLt (lowerEntry 5).2.2 = true := by decide +kernel

theorem covered0 : fs0.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered1 : fs1.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered2 : fs2.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered3 : fs3.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered4 : fs4.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered5 : fs5.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered6 : fs6.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered7 : fs7.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered8 : fs8.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered9 : fs9.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered10 : fs10.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered11 : fs11.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered12 : fs12.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered13 : fs13.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered14 : fs14.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel
theorem covered15 : fs15.all (faceCovered (lowerEntry 5).2.2) = true := by decide +kernel

theorem witness0 : ws0.all (witnessValid (lowerEntry 5).1) = true := by decide +kernel
theorem witness1 : ws1.all (witnessValid (lowerEntry 5).1) = true := by decide +kernel
theorem witness2 : ws2.all (witnessValid (lowerEntry 5).1) = true := by decide +kernel
theorem witness3 : ws3.all (witnessValid (lowerEntry 5).1) = true := by decide +kernel
theorem witness4 : ws4.all (witnessValid (lowerEntry 5).1) = true := by decide +kernel
theorem witness5 : ws5.all (witnessValid (lowerEntry 5).1) = true := by decide +kernel
theorem witness6 : ws6.all (witnessValid (lowerEntry 5).1) = true := by decide +kernel
theorem witness7 : ws7.all (witnessValid (lowerEntry 5).1) = true := by decide +kernel
theorem witness8 : ws8.all (witnessValid (lowerEntry 5).1) = true := by decide +kernel

theorem covered : (lowerEntry 5).1.all (faceCovered (lowerEntry 5).2.2) = true := by
  rw [← faces_eq, List.all_flatten]
  simp only [faceChunks, List.all_cons, List.all_nil, covered0, covered1, covered2, covered3, covered4, covered5, covered6, covered7, covered8, covered9, covered10, covered11, covered12, covered13, covered14, covered15, Bool.and_true]

theorem witnesses : witnessChunks.flatten.all (witnessValid (lowerEntry 5).1) = true := by
  rw [List.all_flatten]
  simp only [witnessChunks, List.all_cons, List.all_nil, witness0, witness1, witness2, witness3, witness4, witness5, witness6, witness7, witness8, Bool.and_true]

theorem cert : vertsCert (lowerEntry 5) = true :=
  vertsCert_of_witnesses (lowerEntry 5) witnessChunks.flatten witnesses_eq sorted covered witnesses

end ConvexUnfolding.SectionJ.Canonical.Lower5

#print axioms ConvexUnfolding.SectionJ.Canonical.Lower5.cert
