module

public import ConvexUnfolding.Nets.Canonical.VertTools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Vertex-list certificate for lower component 1

Generated from inherited literal face/part tables.
Every membership witness is checked in the kernel; chunk binding and the
generic `vertsCert_of_witnesses` theorem produce the inherited certificate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Lower1

open ConvexUnfolding.SectionI.CanB

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

def fs0 : List Nat := [562, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578]
def fs1 : List Nat := [579, 580, 581, 582, 584, 585, 590, 591, 592, 593, 596, 598, 599, 603, 609, 610]
def fs2 : List Nat := [611, 612, 613, 614, 615, 616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626]
def fs3 : List Nat := [627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642]
def fs4 : List Nat := [643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655, 656, 657, 658]
def fs5 : List Nat := [659, 660, 663, 664, 665, 666, 667, 670, 671, 672, 673, 674, 675, 676, 677, 678]
def fs6 : List Nat := [679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 693, 694, 696, 697]
def fs7 : List Nat := [698, 701, 721, 724, 725, 726, 727, 732, 733, 735, 738, 739, 740, 742, 743, 744]
def fs8 : List Nat := [745, 746, 799, 800, 806, 807, 829, 830, 833]

def faceChunks : List (List Nat) := [fs0, fs1, fs2, fs3, fs4, fs5, fs6, fs7, fs8]

def ws0 : List (Nat × Nat) := [(3, 570), (4, 562), (286, 562), (290, 564), (291, 564), (292, 571), (293, 573), (294, 565), (295, 562), (296, 566), (297, 576), (298, 577), (299, 570), (300, 585), (301, 603), (304, 599)]
def ws1 : List (Nat × Nat) := [(305, 639), (306, 640), (307, 590), (308, 591), (309, 641), (310, 609), (311, 611), (312, 610), (313, 574), (314, 579), (315, 614), (316, 567), (317, 568), (318, 622), (319, 619), (320, 625)]
def ws2 : List (Nat × Nat) := [(321, 624), (322, 627), (323, 618), (324, 628), (325, 581), (326, 575), (327, 630), (328, 643), (329, 636), (330, 644), (331, 592), (332, 584), (333, 646), (340, 656), (341, 654), (342, 657)]
def ws3 : List (Nat × Nat) := [(343, 648), (344, 638), (345, 659), (346, 596), (349, 670), (350, 665), (351, 671), (352, 667), (353, 674), (354, 673), (355, 642), (356, 650), (357, 677), (358, 701), (369, 724), (370, 725)]
def ws4 : List (Nat × Nat) := [(371, 726), (374, 724), (402, 742), (403, 739), (404, 743), (405, 732), (406, 721), (407, 745), (414, 735), (415, 727), (416, 806)]

def witnessChunks : List (List (Nat × Nat)) := [ws0, ws1, ws2, ws3, ws4]

theorem faces_eq : faceChunks.flatten = (lowerEntry 1).1 := by decide +kernel
theorem witnesses_eq : witnessChunks.flatten.map Prod.fst = (lowerEntry 1).2.2 := by decide +kernel
theorem sorted : sortedLt (lowerEntry 1).2.2 = true := by decide +kernel

theorem covered0 : fs0.all (faceCovered (lowerEntry 1).2.2) = true := by decide +kernel
theorem covered1 : fs1.all (faceCovered (lowerEntry 1).2.2) = true := by decide +kernel
theorem covered2 : fs2.all (faceCovered (lowerEntry 1).2.2) = true := by decide +kernel
theorem covered3 : fs3.all (faceCovered (lowerEntry 1).2.2) = true := by decide +kernel
theorem covered4 : fs4.all (faceCovered (lowerEntry 1).2.2) = true := by decide +kernel
theorem covered5 : fs5.all (faceCovered (lowerEntry 1).2.2) = true := by decide +kernel
theorem covered6 : fs6.all (faceCovered (lowerEntry 1).2.2) = true := by decide +kernel
theorem covered7 : fs7.all (faceCovered (lowerEntry 1).2.2) = true := by decide +kernel
theorem covered8 : fs8.all (faceCovered (lowerEntry 1).2.2) = true := by decide +kernel

theorem witness0 : ws0.all (witnessValid (lowerEntry 1).1) = true := by decide +kernel
theorem witness1 : ws1.all (witnessValid (lowerEntry 1).1) = true := by decide +kernel
theorem witness2 : ws2.all (witnessValid (lowerEntry 1).1) = true := by decide +kernel
theorem witness3 : ws3.all (witnessValid (lowerEntry 1).1) = true := by decide +kernel
theorem witness4 : ws4.all (witnessValid (lowerEntry 1).1) = true := by decide +kernel

theorem covered : (lowerEntry 1).1.all (faceCovered (lowerEntry 1).2.2) = true := by
  rw [← faces_eq, List.all_flatten]
  simp only [faceChunks, List.all_cons, List.all_nil, covered0, covered1, covered2, covered3, covered4, covered5, covered6, covered7, covered8, Bool.and_true]

theorem witnesses : witnessChunks.flatten.all (witnessValid (lowerEntry 1).1) = true := by
  rw [List.all_flatten]
  simp only [witnessChunks, List.all_cons, List.all_nil, witness0, witness1, witness2, witness3, witness4, Bool.and_true]

theorem cert : vertsCert (lowerEntry 1) = true :=
  vertsCert_of_witnesses (lowerEntry 1) witnessChunks.flatten witnesses_eq sorted covered witnesses

end ConvexUnfolding.SectionJ.Canonical.Lower1

#print axioms ConvexUnfolding.SectionJ.Canonical.Lower1.cert
