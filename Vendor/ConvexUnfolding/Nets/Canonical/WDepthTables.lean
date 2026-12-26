module

public import ConvexUnfolding.Nets.Canonical.WDepthBudget
public import ConvexUnfolding.Nets.Canonical.WDepthFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Bounded depth and geometry certificates for the two actual W trees

The depths witness local error inequalities at each inherited step. The
largest ancestor depths are 97 for A and 15 for B.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def wDepthDataA : List (List Nat) := [
  [6, 15, 14, 7, 8, 12, 13, 22, 19, 14, 18, 17, 13, 7, 20, 21, 16, 15, 8, 9, 32, 28, 31, 43, 27, 28, 44, 22, 21, 22, 24, 23, 21, 22, 19, 16, 18, 19, 20, 10, 14, 10, 9, 11, 10, 15, 11, 17, 9, 11, 10, 11, 12, 8, 13, 12, 9, 22, 26, 25, 22, 26, 30, 29],
  [25, 23, 24, 27, 28, 23, 24, 28, 27, 29, 30, 23, 27, 27, 26, 26, 26, 26, 23, 24, 37, 42, 32, 41, 41, 40, 33, 36, 35, 32, 30, 31, 42, 38, 31, 35, 21, 17, 11, 16, 10, 13, 31, 28, 25, 25, 39, 34, 29, 3, 4, 5, 6, 5, 4, 7, 16, 15, 8, 9, 13, 14, 23, 20],
  [15, 19, 18, 14, 8, 21, 22, 17, 16, 9, 10, 33, 29, 32, 44, 28, 29, 45, 23, 22, 23, 25, 24, 22, 23, 20, 17, 19, 20, 21, 11, 15, 11, 10, 12, 11, 16, 12, 18, 10, 12, 11, 12, 13, 9, 14, 13, 10, 23, 27, 26, 23, 27, 31, 30, 26, 24, 25, 28, 29, 24, 25, 29, 28],
  [30, 31, 24, 28, 28, 27, 27, 27, 27, 24, 25, 38, 43, 33, 42, 42, 41, 34, 37, 36, 33, 31, 32, 43, 39, 32, 36, 22, 18, 12, 17, 11, 14, 32, 29, 26, 26, 40, 35, 30, 3, 7, 4, 5, 6, 2, 24, 3, 33, 32, 25, 26, 30, 31, 8, 11, 16, 12, 13, 17, 23, 10, 9, 14],
  [15, 24, 25, 4, 22, 16, 12, 11, 10, 13, 21, 33, 15, 16, 11, 7, 34, 16, 16, 11, 12, 11, 7, 12, 8, 12, 9, 6, 5, 18, 17, 15, 16, 19, 16, 18, 13, 14, 24, 28, 20, 27, 29, 28, 29, 25, 31, 21, 25, 22, 19, 18, 22, 27, 26, 23, 10, 14, 15, 12, 16, 20, 19, 13],
  [11, 12, 15, 16, 13, 14, 18, 17, 17, 18, 13, 17, 17, 16, 16, 16, 16, 9, 10, 13, 14, 27, 32, 22, 15, 14, 31, 31, 30, 23, 26, 25, 22, 20, 21, 32, 28, 21, 25, 15, 17, 29, 30, 24, 19, 19, 16, 11, 6, 15, 15, 15, 29, 24, 19, 25, 5, 34, 33, 26, 27, 31, 32, 41],
  [38, 33, 37, 36, 32, 26, 39, 40, 35, 34, 27, 28, 6, 51, 47, 14, 13, 12, 15, 50, 62, 46, 47, 13, 9, 63, 18, 41, 40, 14, 13, 9, 41, 10, 14, 11, 8, 7, 43, 42, 40, 41, 38, 35, 37, 38, 39, 29, 33, 29, 28, 30, 29, 34, 30, 36, 28, 30, 29, 30, 31, 27, 32, 31],
  [28, 41, 45, 44, 41, 45, 49, 48, 44, 42, 43, 46, 47, 42, 43, 47, 46, 48, 49, 42, 46, 46, 45, 45, 45, 45, 11, 12, 42, 43, 56, 61, 51, 17, 16, 60, 60, 59, 52, 55, 54, 51, 49, 50, 61, 57, 50, 54, 40, 36, 30, 35, 29, 32, 50, 47, 13, 8, 44, 44, 17, 58, 53, 48],
  [40, 39, 43, 48, 47, 40, 41, 45, 46, 23, 26, 31, 27, 28, 32, 38, 25, 24, 29, 30, 39, 40, 44, 37, 31, 52, 51, 50, 53, 36, 48, 30, 31, 51, 47, 49, 56, 31, 26, 52, 51, 47, 27, 48, 52, 49, 46, 45, 33, 32, 30, 31, 34, 31, 33, 28, 29, 39, 43, 35, 42, 44, 43, 44],
  [40, 46, 36, 40, 37, 34, 33, 37, 42, 41, 38, 25, 29, 30, 27, 31, 35, 34, 28, 26, 27, 30, 31, 28, 29, 33, 32, 32, 33, 28, 32, 32, 31, 31, 31, 31, 49, 50, 28, 29, 42, 47, 37, 55, 54, 46, 46, 45, 38, 41, 40, 37, 35, 36, 47, 43, 36, 40, 30, 32, 44, 45, 39, 34],
  [34, 31, 51, 46, 30, 30, 55, 44, 39, 34, 42, 57, 40, 66, 65, 58, 59, 63, 64, 41, 44, 49, 45, 46, 50, 56, 43, 42, 47, 48, 57, 58, 41, 55, 49, 49, 48, 47, 50, 54, 66, 48, 49, 48, 44, 67, 53, 49, 44, 49, 48, 44, 45, 45, 49, 46, 43, 42, 51, 50, 48, 49, 52, 49],
  [51, 46, 47, 57, 61, 53, 60, 62, 61, 62, 58, 64, 54, 58, 55, 52, 51, 55, 60, 59, 56, 43, 47, 48, 45, 49, 53, 52, 46, 44, 45, 48, 49, 46, 47, 51, 50, 50, 51, 46, 50, 50, 49, 49, 49, 49, 46, 47, 46, 47, 60, 65, 55, 52, 51, 64, 64, 63, 56, 59, 58, 55, 53, 54],
  [65, 61, 54, 58, 48, 50, 62, 63, 57, 52, 52, 49, 48, 43, 48, 48, 52, 62, 57, 52, 22, 41, 31, 30, 23, 24, 28, 29, 6, 9, 14, 10, 11, 15, 21, 8, 7, 12, 13, 22, 23, 42, 20, 14, 50, 49, 48, 51, 19, 31, 13, 14, 49, 45, 32, 54, 14, 9, 50, 49, 45, 10, 46, 50],
  [47, 44, 43, 16, 15, 13, 14, 17, 14, 16, 11, 12, 22, 26, 18, 25, 27, 26, 27, 23, 29, 19, 23, 20, 17, 16, 20, 25, 24, 21, 8, 12, 13, 10, 14, 18, 17, 11, 9, 10, 13, 14, 11, 12, 16, 15, 15, 16, 11, 15, 15, 14, 14, 14, 14, 47, 48, 11, 12, 25, 30, 20, 53, 52],
  [29, 29, 28, 21, 24, 23, 20, 18, 19, 30, 26, 19, 23, 13, 15, 27, 28, 22, 17, 17, 14, 49, 44, 13, 13, 53, 27, 22, 17, 40, 58, 49, 48, 41, 42, 46, 47, 24, 27, 32, 28, 29, 33, 39, 26, 25, 30, 31, 40, 41, 59, 38, 32, 67, 66, 65, 68, 37, 49, 31, 32, 66, 62, 50],
  [71, 32, 27, 67, 66, 62, 28, 63, 67, 64, 61, 60, 34, 33, 31, 32, 35, 32, 34, 29, 30, 40, 44, 36, 43, 45, 44, 45, 41, 47, 37, 41, 38, 35, 34, 38, 43, 42, 39, 26, 30, 31, 28, 32, 36, 35, 29, 27, 28, 31, 32, 29, 30, 34, 33, 33, 34, 29, 33, 33, 32, 32, 32, 32],
  [64, 65, 29, 30, 43, 48, 38, 70, 69, 47, 47, 46, 39, 42, 41, 38, 36, 37, 48, 44, 37, 41, 31, 33, 45, 46, 40, 35, 35, 32, 66, 61, 31, 31, 70, 45, 40, 35, 39, 23, 48, 47, 40, 41, 45, 46, 23, 26, 31, 27, 28, 32, 38, 25, 24, 29, 30, 39, 40, 24, 37, 31, 32, 31],
  [30, 33, 36, 48, 30, 31, 31, 27, 49, 36, 31, 26, 32, 31, 27, 27, 28, 32, 29, 26, 25, 33, 32, 30, 31, 34, 31, 33, 28, 29, 39, 43, 35, 42, 44, 43, 44, 40, 46, 36, 40, 37, 34, 33, 37, 42, 41, 38, 25, 29, 30, 27, 31, 35, 34, 28, 26, 27, 30, 31, 28, 29, 33, 32],
  [32, 33, 28, 32, 32, 31, 31, 31, 31, 29, 30, 28, 29, 42, 47, 37, 35, 34, 46, 46, 45, 38, 41, 40, 37, 35, 36, 47, 43, 36, 40, 30, 32, 44, 45, 39, 34, 34, 31, 31, 26, 30, 30, 35, 44, 39, 34, 24, 76, 33, 32, 25, 26, 30, 31, 8, 11, 16, 12, 13, 17, 23, 10, 9],
  [14, 15, 24, 25, 77, 22, 16, 85, 84, 83, 86, 21, 33, 15, 16, 84, 80, 34, 89, 16, 11, 85, 84, 80, 12, 81, 85, 82, 79, 78, 18, 17, 15, 16, 19, 16, 18, 13, 14, 24, 28, 20, 27, 29, 28, 29, 25, 31, 21, 25, 22, 19, 18, 22, 27, 26, 23, 10, 14, 15, 12, 16, 20, 19],
  [13, 11, 12, 15, 16, 13, 14, 18, 17, 17, 18, 13, 17, 17, 16, 16, 16, 16, 82, 83, 13, 14, 27, 32, 22, 88, 87, 31, 31, 30, 23, 26, 25, 22, 20, 21, 32, 28, 21, 25, 15, 17, 29, 30, 24, 19, 19, 16, 84, 79, 15, 15, 88, 29, 24, 19, 22, 25, 31, 30, 23, 24, 28, 29],
  [6, 9, 14, 10, 11, 15, 21, 8, 7, 12, 13, 22, 23, 26, 20, 14, 34, 33, 32, 35, 19, 31, 13, 14, 33, 29, 32, 38, 14, 9, 34, 33, 29, 10, 30, 34, 31, 28, 27, 16, 15, 13, 14, 17, 14, 16, 11, 12, 22, 26, 18, 25, 27, 26, 27, 23, 29, 19, 23, 20, 17, 16, 20, 25],
  [24, 21, 8, 12, 13, 10, 14, 18, 17, 11, 9, 10, 13, 14, 11, 12, 16, 15, 15, 16, 11, 15, 15, 14, 14, 14, 14, 31, 32, 11, 12, 25, 30, 20, 37, 36, 29, 29, 28, 21, 24, 23, 20, 18, 19, 30, 26, 19, 23, 13, 15, 27, 28, 22, 17, 17, 14, 33, 28, 13, 13, 37, 27, 22],
  [17, 41, 59, 42, 68, 67, 60, 61, 65, 66, 75, 72, 67, 71, 70, 66, 60, 73, 74, 69, 68, 61, 62, 43, 85, 81, 51, 50, 49, 52, 84, 96, 80, 81, 50, 46, 97, 55, 75, 74, 51, 50, 46, 75, 47, 51, 48, 45, 44, 77, 76, 74, 75, 72, 69, 71, 72, 73, 63, 67, 63, 62, 64, 63],
  [68, 64, 70, 62, 64, 63, 64, 65, 61, 66, 65, 62, 75, 79, 78, 75, 79, 83, 82, 78, 76, 77, 80, 81, 76, 77, 81, 80, 82, 83, 76, 80, 80, 79, 79, 79, 79, 48, 49, 76, 77, 90, 95, 85, 54, 53, 94, 94, 93, 86, 89, 88, 85, 83, 84, 95, 91, 84, 88, 74, 70, 64, 69, 63],
  [66, 84, 81, 50, 45, 78, 78, 54, 92, 87, 82, 58, 43, 67, 66, 59, 60, 64, 65, 42, 45, 50, 46, 47, 51, 57, 44, 43, 48, 49, 58, 59, 44, 56, 50, 52, 51, 50, 53, 55, 67, 49, 50, 51, 47, 68, 56, 50, 45, 52, 51, 47, 46, 48, 52, 49, 46, 45, 52, 51, 49, 50, 53, 50],
  [52, 47, 48, 58, 62, 54, 61, 63, 62, 63, 59, 65, 55, 59, 56, 53, 52, 56, 61, 60, 57, 44, 48, 49, 46, 50, 54, 53, 47, 45, 46, 49, 50, 47, 48, 52, 51, 51, 52, 47, 51, 51, 50, 50, 50, 50, 49, 50, 47, 48, 61, 66, 56, 55, 54, 65, 65, 64, 57, 60, 59, 56, 54, 55],
  [66, 62, 55, 59, 49, 51, 63, 64, 58, 53, 53, 50, 51, 46, 49, 49, 55, 63, 58, 53, 1, 2]]

def wDepthA (g : Nat) : Nat := lk 0 wDepthDataA g

private theorem w_step_A_0 : (trA.getD 0 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_1 : (trA.getD 1 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_2 : (trA.getD 2 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_3 : (trA.getD 3 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_4 : (trA.getD 4 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_5 : (trA.getD 5 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_6 : (trA.getD 6 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_7 : (trA.getD 7 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_8 : (trA.getD 8 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_9 : (trA.getD 9 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_10 : (trA.getD 10 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_11 : (trA.getD 11 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_12 : (trA.getD 12 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_13 : (trA.getD 13 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_14 : (trA.getD 14 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_15 : (trA.getD 15 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_16 : (trA.getD 16 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_17 : (trA.getD 17 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_18 : (trA.getD 18 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_19 : (trA.getD 19 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_20 : (trA.getD 20 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_21 : (trA.getD 21 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_22 : (trA.getD 22 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_23 : (trA.getD 23 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_24 : (trA.getD 24 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_25 : (trA.getD 25 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_26 : (trA.getD 26 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel
private theorem w_step_A_27 : (trA.getD 27 []).all (fun c => wBoundStep fcA wDepthA (decStep c))=true := by decide +kernel

theorem w_step_A (s : Step) (hs : s∈stepsA) : wBoundStep fcA wDepthA s=true := by
  have ht : trA.all (fun b => b.all (fun c => wBoundStep fcA wDepthA (decStep c)))=true := by
    change (trA.getD 0 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 1 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 2 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 3 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 4 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 5 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 6 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 7 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 8 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 9 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 10 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 11 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 12 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 13 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 14 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 15 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 16 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 17 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 18 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 19 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 20 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 21 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 22 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 23 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 24 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 25 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 26 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && ((trA.getD 27 []).all (fun c => wBoundStep fcA wDepthA (decStep c)) && (true))))))))))))))))))))))))))))=true
    rw [w_step_A_0, w_step_A_1, w_step_A_2, w_step_A_3, w_step_A_4, w_step_A_5, w_step_A_6, w_step_A_7, w_step_A_8, w_step_A_9, w_step_A_10, w_step_A_11, w_step_A_12, w_step_A_13, w_step_A_14, w_step_A_15, w_step_A_16, w_step_A_17, w_step_A_18, w_step_A_19, w_step_A_20, w_step_A_21, w_step_A_22, w_step_A_23, w_step_A_24, w_step_A_25, w_step_A_26, w_step_A_27]
    rfl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
  obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp hc
  exact List.all_eq_true.mp (List.all_eq_true.mp ht b hb) c hm

def wDepthDataB : List (List Nat) := [
  [2, 3, 11, 10, 9, 12, 10, 6, 15, 11, 10, 6, 7, 11, 8, 5, 4, 8, 9, 14, 13, 10, 5, 14, 1, 2, 3, 11, 10, 9, 12, 10, 6, 15, 11, 10, 6, 7, 11, 8, 5, 4, 8, 9, 14, 13, 10, 5, 14]]

def wDepthB (g : Nat) : Nat := lk 0 wDepthDataB g

private theorem w_step_B_0 : (trB.getD 0 []).all (fun c => wBoundStep fcB wDepthB (decStep c))=true := by decide +kernel

theorem w_step_B (s : Step) (hs : s∈stepsB) : wBoundStep fcB wDepthB s=true := by
  have ht : trB.all (fun b => b.all (fun c => wBoundStep fcB wDepthB (decStep c)))=true := by
    change (trB.getD 0 []).all (fun c => wBoundStep fcB wDepthB (decStep c)) && (true)=true
    rw [w_step_B_0]
    rfl
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hs
  obtain ⟨b,hb,hm⟩ := List.mem_flatten.mp hc
  exact List.all_eq_true.mp (List.all_eq_true.mp ht b hb) c hm

private theorem w_point_data :
    FlatData.vxy.all (fun xs => xs.all (fun p => decide (n1 (toQ p)≤power 800)))=true := by
  simp only [pointBound_eq]; decide +kernel

private theorem w_getD_prop {α : Type} (xs : List α) (d : α) (P : α → Prop)
    (hd : P d) (hs : ∀ x∈xs, P x) (i : Nat) : P (xs.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases he : xs[i]? with
  | none => exact hd
  | some a => exact hs a (List.mem_of_getElem? he)

theorem w_flat_point_bound (fc : Nat → Tri3) (f k : Nat) : n1 (cpt fc f k)≤power 800 := by
  unfold cpt
  rw [FlatSep.pt_eq_lk]
  unfold lk
  let good := fun p => decide (n1 (toQ p)≤power 800)
  have hl : (FlatData.vxy.getD (cornerId (fc f) k/64) []).all good=true := by
    apply w_getD_prop FlatData.vxy [] (fun xs => xs.all good=true) rfl
    intro xs hm
    exact List.all_eq_true.mp w_point_data xs hm
  apply w_getD_prop _ (0,0) (fun p => n1 (toQ p)≤power 800) (by decide +kernel)
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp hl p hp)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_step_A
#print axioms ConvexUnfolding.SectionJ.Canonical.w_step_B
#print axioms ConvexUnfolding.SectionJ.Canonical.w_flat_point_bound
