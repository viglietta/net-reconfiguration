module

public import ConvexUnfolding.Nets.Canonical.Geo
public import ConvexUnfolding.Nets.Exterior.ExteriorDecode

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Theorem B: the canonical exterior `e0` and the reduction of `CanonicalSpec`

Defined here:

* `e0Mask`, the integer `canonical_mask` of Python `ExteriorBlueprint`, and `e0`, its 2697 bits in sorted exterior-label order
  (bit `i` = `e0Mask >>> i &&& 1`, Python `mask_of`). Input independence of the mask is Lemma 1 of
  the design notes (prose + script), and is not needed in Lean: `e0` is one fixed word.

Proved here:

* `e0_length`: `e0.length = 2697`;
* `canonical_of_acc`: `Interface.CanonicalSpec extW` for every exterior decider `extW` with the
  meaning `extAccOf extW x e = decode (srcN x) e && acc x e` (the form of
  `Ext.extWOf_meaning`), provided `decode N e0 = true` for `N ≥ 1` and `acc x e0 = true` on
  valid words;
* `canonical_of_x1x2`: the same with `acc` the Interface's
  `x1 x e && (match parseMesh (bodyW x) with | some m => x2 m (srcN x) e | none => false)`,
  reducing `acc x e0` to Proposition C (`x1 x e0 = true`) and Proposition W
  (`x2 (mesh x) (srcN x) e0 = true`) through `parseMesh (bodyW x) = some (mesh x)`
  (`Interface.hParse_of_contract`).

These are the explicit hypotheses `hDec`, `hX1`, `hX2`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionH.Reduction.Geometry
open ConvexUnfolding.SectionH.CountingExterior

/-- Python `ExteriorBlueprint.canonical_mask()` as an integer (bit `i` = exterior label `i`). -/
def e0Mask : Nat := 55991934666872412533462015109454552743997464002999808069371862528545662244991073256071287675607238493236213989828486572341970214715323557994657515740717022726086307348125278004367192995799898842639605044479216800027054663653999949119934950973767742245763837918458437348319877702438510725239021223125751681892515087060126252186597510804517103716795522180163646724891860198404245844479214549405377293178078958184135208645278811528238169983723500370962020232346650228099930358129743153295766084141967691786186682680821539559609037230451021830618391805591261943890609082991470211602612291994547043518178805721544666805903279217743448479310531207629947080607721789564729054718162949404392705314045914356751520412661653847190096534929998058390115222095685011493182601414434749872249042814070070014697134152637728025567

/-- **The canonical exterior state** `e0` as a 2697-bit word in sorted exterior-label order. -/
def e0 : W := (List.range 2697).map (fun i => e0Mask.testBit i)

theorem e0_length : e0.length=Kext := by simp [e0, Kext]

/-- **Theorem B, reduced to its three tests.** For any exterior decider with the meaning
`decode && acc`, the canonical exterior is accepted on every valid word if it decodes and
passes `acc`. -/
theorem canonical_of_acc (extW : W → W) (acc : W → W → Bool)
    (hMean : ∀x src e, BinarySource.parse x=some src →
      extAccOf extW x e=(ExteriorDecode.decode (srcN x) e && acc x e))
    (hDec : ∀N, 1≤N → ExteriorDecode.decode N e0=true)
    (hAcc : ∀x src, BinarySource.parse x=some src → acc x e0=true) :
    CanonicalSpec extW := by
  intro x src hp
  refine ⟨e0, e0_length, ?_⟩
  have hN : 1≤srcN x := by
    rw [srcN_of_parse hp]; exact ExteriorCount.nSrc_pos x src hp
  rw [hMean x src e0 hp, hDec _ hN, hAcc x src hp]
  rfl

/-- **Theorem B for the interface's `acc`**: `decode e0`, Proposition C (`x1`) and
Proposition W (`x2` on the body mesh) give `CanonicalSpec`. -/
theorem canonical_of_x1x2 (extW bodyW : W → W) (x1 : W → W → Bool)
    (x2 : MaskAdapter.Mesh → Nat → W → Bool) (mesh : W → MaskAdapter.Mesh)
    (hMean : ∀x src e, BinarySource.parse x=some src →
      extAccOf extW x e=(ExteriorDecode.decode (srcN x) e &&
        (x1 x e && (match BinaryTarget.parseMesh (bodyW x) with
          | some m => x2 m (srcN x) e | none => false))))
    (hParse : ∀x src, BinarySource.parse x=some src → BinaryTarget.parseMesh (bodyW x)=some (mesh x))
    (hDec : ∀N, 1≤N → ExteriorDecode.decode N e0=true)
    (hX1 : ∀x src, BinarySource.parse x=some src → x1 x e0=true)
    (hX2 : ∀x src, BinarySource.parse x=some src → x2 (mesh x) (srcN x) e0=true) :
    CanonicalSpec extW := by
  refine canonical_of_acc extW _ hMean hDec ?_
  intro x src hp
  rw [hParse x src hp, hX1 x src hp]
  simp only [Bool.true_and]
  exact hX2 x src hp

end ConvexUnfolding.SectionI.CanB
