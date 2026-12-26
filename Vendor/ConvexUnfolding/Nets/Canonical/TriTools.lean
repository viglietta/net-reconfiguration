module

public import ConvexUnfolding.Nets.Canonical.LayoutCodeData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Binding the symbolic layout to the recorded triangles

Original points use the inherited `foot_rec` theorem. Appended points use exact
reflection checks, and the face labels use separate Nat-only checks. Their
soundness gives precisely the inherited `triCheck`, without changing its layout
or its footprint. Concrete checks are supplied by subsequent modules.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def originalPointIndex (v : Nat) : Nat := if un1 v < 285 then un1 v else un1 v + 3

def recordFoot (v : Nat) : Q2 := lk 64 ptsC (0, 0) (originalPointIndex v)

theorem footP_record (v : Nat) (hv : v < 902) : footP v = recordFoot v := by
  have hu : un1 v < 901 := by unfold un1; split <;> omega
  exact of_decide_eq_true (List.all_eq_true.mp foot_rec (un1 v) (List.mem_range.mpr hu))

def recordPointIndex (i : Nat) : Nat := if i < 902 then originalPointIndex i else i + 2

def reflectionCheck (q : Nat) : Bool :=
  let c := lk 64 codeListC (0, 0, 0) q
  decide (c.1 < 902) && decide (c.2.1 < 902) && decide (c.2.2 < 902) &&
    decide ((codePoint recordFoot c).1 = lk 64 ptsC (0, 0) (q + 904))

theorem reflectionCheck_sound (q : Nat) (h : reflectionCheck q = true) :
    (codePoint footP (lk 64 codeListC (0, 0, 0) q)).1 =
      lk 64 ptsC (0, 0) (q + 904) := by
  simp only [reflectionCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have he : codePoint footP (lk 64 codeListC (0, 0, 0) q) =
      codePoint recordFoot (lk 64 codeListC (0, 0, 0) q) := by
    unfold codePoint
    rw [footP_record _ h.1.1.1, footP_record _ h.1.1.2, footP_record _ h.1.2]
  rw [he]
  exact h.2

theorem actual_layout_point
    (hr : ∀ q, q < 660 → reflectionCheck q = true) (i : Nat) (hi : i < 1562) :
    lP footP 1 (layoutV footP) i = lk 64 ptsC (0, 0) (recordPointIndex i) := by
  rw [layoutV_code, layoutCodes_table]
  change (if i < 902 then footP i else
    (((codeS6.1.map (codePoint footP)).getD (i - 902) ((0, 0), 0)).1)) = _
  by_cases hs : i < 902
  · rw [ite_eq_left hs]
    simpa only [recordPointIndex, ite_eq_left hs, recordFoot] using footP_record i hs
  · rw [ite_eq_right hs, code_list]
    have hq : i - 902 < codeListC.flatten.length := by rw [code_length]; omega
    rw [getD_lt _ (by rw [List.length_map]; exact hq), List.getElem_map]
    have he : codeListC.flatten[i - 902] = lk 64 codeListC (0, 0, 0) (i - 902) := by
      rw [← getD_lt _ hq, flatten_getD codeListC code_shape]
    rw [he, reflectionCheck_sound (i - 902) (hr _ (by omega))]
    simp only [recordPointIndex, ite_eq_right hs]
    rw [show i - 902 + 904 = i + 2 by omega]

def faceCodeCheck (q : Nat) : Bool :=
  (triList (codeFace q)).all (fun i => decide (i < 1562)) &&
    decide ((triList (codeFace q)).map recordPointIndex = triList (lk 64 facesC (0, 0, 0) q))

theorem triCheck_of_code_checks
    (hr : ∀ q, q < 660 → reflectionCheck q = true) (q : Nat) (hq : q < 1797)
    (hf : faceCodeCheck q = true) : triCheck q = true := by
  simp only [faceCodeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  unfold triCheck
  apply decide_eq_true_eq.mpr
  rw [actual_code_face footP q hq]
  calc
    (triList (codeFace q)).map (lP footP 1 (layoutV footP)) =
        ((triList (codeFace q)).map recordPointIndex).map (fun i => lk 64 ptsC (0, 0) i) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      exact actual_layout_point hr i (hf.1 i hi)
    _ = triL q := by rw [hf.2]; rfl

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.actual_layout_point
#print axioms ConvexUnfolding.SectionJ.Canonical.triCheck_of_code_checks
