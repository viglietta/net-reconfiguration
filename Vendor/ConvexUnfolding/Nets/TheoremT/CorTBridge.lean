module

public import ConvexUnfolding.Nets.TheoremT.ConBody
public import ConvexUnfolding.Nets.Fibers.H2Witness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem T: FIB's cut-edge witness from `CorTF` (faces of the tree only)

Module `ConvexUnfolding.Nets.TheoremT.CorTBridge`, namespace `ConvexUnfolding.SectionI.TheoremT`.

FIB's `H2W.CorT` quantifies over all face indices `f, g`; Theorem T (`corT_con_body`) holds for the faces `f, g < F`
of the tree (`CorTF`). FIB's `cut_witness` / `cut_check_false` only use the two faces `L, Rt < F` at the cut edge.
This module re-proves them from `CorTF` (`cut_witness_F`, `cut_check_false_F`), with FIB's proof text (from
`ConvexUnfolding.Nets.Fibers.H2Witness`) and FIB's lemmas, so that `corT_con_body` plugs in directly. Also `corT_of_corTF`: `CorTF`
for every `F` gives FIB's `CorT`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.Fib.H2W

theorem corT_of_corTF (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ : Rat) (h : ∀ F, CorTF F X Lay V Adm C Γ) : CorT X Lay V Adm C Γ :=
  ⟨fun f g wa wb wc ha hb hc hC => (h (f+g+1)).1 f g wa wb wc (by omega) (by omega) ha hb hc hC,
   fun f g wa wb wc ha hb hc hD0 hD1 => (h (f+g+1)).2 f g wa wb wc (by omega) (by omega) ha hb hc hD0 hD1⟩

theorem cut_witness_F (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ : Rat) (hT : CorTF F X Lay V Adm C Γ)
    (L Rt : Nat) (hL : L < F) (hR : Rt < F) (hLR : L ≠ Rt) (lam : Rat) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hA0 : Adm e0) (hA1 : Adm e1) (hA2 : Adm e2) (hAL : Adm (1 - lam, lam, 0)) (hAR : Adm (lam, 1 - lam, 0))
    (hgl : (Lay Rt).a = (Lay L).b ∧ (Lay Rt).b = (Lay L).a)
    (hccwL : 0 < orient (X L).a (X L).b (X L).c) (hccwR : 0 < orient (X Rt).a (X Rt).b (X Rt).c)
    (hcutL : Γ < D1val Lay V L Rt e0 e1 (lam, 1 - lam, 0))
    (hcutR : Γ < D1val Lay V Rt L e0 e1 (1 - lam, lam, 0))
    (hsL1 : C < Dval Lay L Rt e1 e2 (lam, 1 - lam, 0)) (hsL2 : C < Dval Lay L Rt e2 e0 (lam, 1 - lam, 0))
    (hsR1 : C < Dval Lay Rt L e1 e2 (1 - lam, lam, 0)) (hsR2 : C < Dval Lay Rt L e2 e0 (1 - lam, lam, 0)) :
    OverlapWitness F X := by
  obtain ⟨hTi, hTii⟩ := hT
  -- the layout cut-side determinants vanish: both copies of `p` are the same layout point on `xy`
  have hpt : carry (Lay Rt) (lam, 1 - lam, 0) = carry (Lay L) (1 - lam, lam, 0) := by
    unfold carry combination; rw [hgl.1, hgl.2]; ext <;> simp only <;> grind
  have hD0L : Dval Lay L Rt e0 e1 (lam, 1 - lam, 0) = 0 := by
    rw [dval_orient, carry_e0, carry_e1, hpt]
    exact orient_point_ab (Lay L) (1 - lam) lam (by grind)
  have hpt' : carry (Lay L) (1 - lam, lam, 0) = carry (Lay Rt) (lam, 1 - lam, 0) := hpt.symm
  have hD0R : Dval Lay Rt L e0 e1 (1 - lam, lam, 0) = 0 := by
    rw [dval_orient, carry_e0, carry_e1, hpt']
    exact orient_point_ab (Lay Rt) lam (1 - lam) (by grind)
  -- Theorem T on the six determinants
  have c1 := hTii L Rt e0 e1 (lam, 1 - lam, 0) hL hR hA0 hA1 hAR hD0L hcutL
  have c2 := hTi L Rt e1 e2 (lam, 1 - lam, 0) hL hR hA1 hA2 hAR hsL1
  have c3 := hTi L Rt e2 e0 (lam, 1 - lam, 0) hL hR hA2 hA0 hAR hsL2
  have c4 := hTii Rt L e0 e1 (1 - lam, lam, 0) hR hL hA0 hA1 hAL hD0R hcutR
  have c5 := hTi Rt L e1 e2 (1 - lam, lam, 0) hR hL hA1 hA2 hAL hsR1
  have c6 := hTi Rt L e2 e0 (1 - lam, lam, 0) hR hL hA2 hA0 hAL hsR2
  rw [dval_orient, carry_e0, carry_e1] at c1 c4
  rw [dval_orient, carry_e1, carry_e2] at c2 c5
  rw [dval_orient, carry_e2, carry_e0] at c3 c6
  -- the developed copies of `p` and their own-face orientations
  have o1 := orient_point_ab (X L) (1 - lam) lam (by grind)
  have o2 := orient_point_bc (X L) (1 - lam) lam (by grind)
  have o3 := orient_point_ca (X L) (1 - lam) lam (by grind)
  have o4 := orient_point_ab (X Rt) lam (1 - lam) (by grind)
  have o5 := orient_point_bc (X Rt) lam (1 - lam) (by grind)
  have o6 := orient_point_ca (X Rt) lam (1 - lam) (by grind)
  have p2 : 0 < (1 - lam) * orient (X L).a (X L).b (X L).c := Rat.mul_pos (by grind) hccwL
  have p3 : 0 < lam * orient (X L).a (X L).b (X L).c := Rat.mul_pos hl0 hccwL
  have p5 : 0 < lam * orient (X Rt).a (X Rt).b (X Rt).c := Rat.mul_pos hl0 hccwR
  have p6 : 0 < (1 - lam) * orient (X Rt).a (X Rt).b (X Rt).c := Rat.mul_pos (by grind) hccwR
  refine overlap_of_mid F X L Rt hL hR hLR (carry (X L) (1 - lam, lam, 0)) (carry (X Rt) (lam, 1 - lam, 0))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [o1]; grind
  · rw [o2]; grind
  · rw [o3]; grind
  · rw [o4]; grind
  · rw [o5]; grind
  · rw [o6]; grind

theorem cut_check_false_F (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (hu : MaskUnfolding m mask X) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ : Rat) (hT : CorTF m.faces.length X Lay V Adm C Γ)
    (L Rt : Nat) (hL : L < m.faces.length) (hR : Rt < m.faces.length) (hLR : L ≠ Rt) (lam : Rat)
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (hA0 : Adm e0) (hA1 : Adm e1) (hA2 : Adm e2) (hAL : Adm (1 - lam, lam, 0)) (hAR : Adm (lam, 1 - lam, 0))
    (hgl : (Lay Rt).a = (Lay L).b ∧ (Lay Rt).b = (Lay L).a)
    (hccwL : 0 < orient (X L).a (X L).b (X L).c) (hccwR : 0 < orient (X Rt).a (X Rt).b (X Rt).c)
    (hcutL : Γ < D1val Lay V L Rt e0 e1 (lam, 1 - lam, 0))
    (hcutR : Γ < D1val Lay V Rt L e0 e1 (1 - lam, lam, 0))
    (hsL1 : C < Dval Lay L Rt e1 e2 (lam, 1 - lam, 0)) (hsL2 : C < Dval Lay L Rt e2 e0 (lam, 1 - lam, 0))
    (hsR1 : C < Dval Lay Rt L e1 e2 (1 - lam, lam, 0)) (hsR2 : C < Dval Lay Rt L e2 e0 (1 - lam, lam, 0)) :
    MaskAdapter.check m mask = false :=
  mask_check_false_of_overlap m mask X hu
    (cut_witness_F m.faces.length X Lay V Adm C Γ hT L Rt hL hR hLR lam hl0 hl1 hA0 hA1 hA2 hAL hAR hgl
      hccwL hccwR hcutL hcutR hsL1 hsL2 hsR1 hsR2)

end ConvexUnfolding.SectionI.TheoremT
