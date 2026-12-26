module

public import ConvexUnfolding.Nets.Strong.LemmaP
public import ConvexUnfolding.Input.BinaryTargetValidation
public import ConvexUnfolding.Nets.Body.Interface

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `CornersDistinct` for every valid mesh, hence for the constructed body

Module `ConvexUnfolding.Nets.Strong.BodyCorners`,
namespace `ConvexUnfolding.SectionI.Strong.BodyCorners`.

Proved:

* `area_corners`: a spatial triangle with an `AreaCertificate` (nonzero doubled area `δ` with
  `δ² = |u × v|²`) has three distinct corners;
* **`cornersDistinct_of_valid`**: `MeshValid m → CornersDistinct m` (no polytope argument is
  needed: the mesh check already certifies nonzero face areas);
* **`body_cornersDistinct`**: under Theorem V's specification (`TheoremVSpec (Con.bodyData H)`,
  proved as `Val.theoremV`), `CornersDistinct (meshOf (Con.bodyData H x))` for every parsed `x`.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.BodyCorners

open ConvexUnfolding.MaskAdapter ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI.Strong.LemmaP (CornersDistinct)

theorem area_corners (q : SpatialTriangle) (d : Rat) (h : AreaCertificate q d) :
    q.a≠q.b ∧ q.a≠q.c ∧ q.b≠q.c := by
  obtain ⟨hd, he⟩ := h
  obtain ⟨⟨ax, ay, az⟩, ⟨bx, by', bz⟩, ⟨cx, cy, cz⟩⟩ := q
  simp only [sideU, sideV, RationalArea.sub3, RationalArea.cross3, RationalArea.sq3, RationalArea.dot3] at he
  have key : d*d=0 → False := fun h0 => hd ((Rat.mul_eq_zero.mp h0).elim id id)
  refine ⟨fun hab => key ?_, fun hac => key ?_, fun hbc => key ?_⟩
  · simp only [RationalArea.Q3.mk.injEq] at hab
    obtain ⟨h1, h2, h3⟩ := hab
    subst h1 h2 h3; grind
  · simp only [RationalArea.Q3.mk.injEq] at hac
    obtain ⟨h1, h2, h3⟩ := hac
    subst h1 h2 h3; grind
  · simp only [RationalArea.Q3.mk.injEq] at hbc
    obtain ⟨h1, h2, h3⟩ := hbc
    subst h1 h2 h3; grind

/-- **Every valid mesh has faces with three distinct corner points.** -/
theorem cornersDistinct_of_valid (m : Mesh) (hm : MeshValid m) : CornersDistinct m := by
  intro f hf a b hab
  obtain ⟨h1, h2, h3⟩ := area_corners _ _ (hm.2.1 f hf).2
  rcases MaskPermutation.fin3_cases a with rfl | rfl | rfl <;>
    rcases MaskPermutation.fin3_cases b with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab
    | exact h1 | exact h2 | exact h3
    | exact fun e => h1 e.symm | exact fun e => h2 e.symm | exact fun e => h3 e.symm

/-- **`CornersDistinct` for the constructed body**, from Theorem V's specification. -/
theorem body_cornersDistinct (H : Interface.W → Nat) (hV : Interface.TheoremVSpec (Con.bodyData H))
    (x : Interface.W) (src : BinarySource.Source) (hp : BinarySource.parse x=some src) :
    CornersDistinct (Interface.meshOf (Con.bodyData H x)) := by
  obtain ⟨_, hs, _⟩ := hV x src hp
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hs
  have : Interface.meshOf (Con.bodyData H x)=m := by
    unfold Interface.meshOf; rw [hm]; rfl
  rw [this]
  exact cornersDistinct_of_valid m (BinaryTarget.meshFromData_valid _ m hm)

end ConvexUnfolding.SectionI.Strong.BodyCorners
