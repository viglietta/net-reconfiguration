module

public import ConvexUnfolding.Nets.Canonical.DecodeDataG0
public import ConvexUnfolding.Nets.Canonical.DecodeDataG1
public import ConvexUnfolding.Nets.Canonical.DecodeDataU
public import ConvexUnfolding.Nets.Canonical.DecodeDataA
public import ConvexUnfolding.Nets.Canonical.CanonicalExt

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The canonical exterior decodes: `decode N e0 = true`

Proved here:

* **`decode_e0 : ExteriorDecode.decode 1 e0 = true`** (tests D1–D7 of the unchanged `decode`). The 19 `treeParts` calls (13 guards, 3 baselines, upper, lower, all faces) and the
  labellings used by D5/D6 are replaced by the kernel-checked certificates of
  `ConvexUnfolding.Nets.Canonical.DecodeData*` (`tp_cert`); the rest is evaluated by the kernel;
* `decode_e0_all : ∀ N, 1 ≤ N → decode N e0 = true` (with EXT's `Ext.decode_indep`);
* `canonical_extWOfP'`: Theorem B for EXT's `extWOfP` and CON's body with the hypothesis `hDec`
  of `canonical_extWOfP` discharged; what remains are X1 (`hX1`) and X2 (`hX2`) and the
  parameter-program meanings / `hParse`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.CanB.DecodeData
open Complexity

set_option maxRecDepth 100000

theorem roots_low : roots 1797 lowerV L_low.flatten=[561,562,837,838,1248,1249] := by
  rw [roots_fast lowerV L_low (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- **The canonical exterior passes `decode`**. -/
theorem decode_e0 : decode 1 e0=true := by
  unfold decode
  rw [show SectionC.FixedGuardData.guards=[SectionC.FixedGuardData.guard0,
    SectionC.FixedGuardData.guard1, SectionC.FixedGuardData.guard2, SectionC.FixedGuardData.guard3,
    SectionC.FixedGuardData.guard4, SectionC.FixedGuardData.guard5, SectionC.FixedGuardData.guard6,
    SectionC.FixedGuardData.guard7, SectionC.FixedGuardData.guard8, SectionC.FixedGuardData.guard9,
    SectionC.FixedGuardData.guard10, SectionC.FixedGuardData.guard11,
    SectionC.FixedGuardData.guard12] from rfl, baselineRows_eq]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [tp_g0.2, tp_g1.2, tp_g2.2, tp_g3.2, tp_g4.2, tp_g5.2, tp_g6.2, tp_g7.2, tp_g8.2, tp_g9.2,
    tp_g10.2, tp_g11.2, tp_g12.2, tp_b0.2, tp_b1.2, tp_b2.2, tp_up.2, tp_up.1, tp_low.2, tp_low.1,
    tp_all.2, roots_low]
  decide +kernel

theorem decode_e0_all (N : Nat) (hN : 1≤N) : decode N e0=true := by
  rw [Ext.decode_indep N hN]; exact decode_e0

/-- **Theorem B for EXT's decider and CON's body, `decode` discharged.** -/
theorem canonical_extWOfP' (H : W → Nat) (x1 : W → W → Bool) (x1W x2W bodyW : W → W)
    (h1 : ∀x e, (x1W (pairWords x e)).headD false=x1 x e)
    (h2 : ∀x bits e, (x2W (pairWords x (pairWords bits e))).headD false=
      (match BinaryTarget.parseMesh bits with | some m => Ext.x2 m (srcN x) e | none => false))
    (hParse : ∀x src, BinarySource.parse x=some src →
      BinaryTarget.parseMesh (bodyW x)=some (meshOf (Con.bodyData H x)))
    (hX1 : ∀x src, BinarySource.parse x=some src → x1 x e0=true)
    (hX2 : ∀x src, BinarySource.parse x=some src → Ext.x2 (meshOf (Con.bodyData H x)) (srcN x) e0=true) :
    CanonicalSpec (Ext.extWOfP x1W x2W bodyW) :=
  canonical_extWOfP H x1 x1W x2W bodyW h1 h2 hParse decode_e0 hX1 hX2

end ConvexUnfolding.SectionI.CanB
