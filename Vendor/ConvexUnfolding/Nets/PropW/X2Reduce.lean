module

public import ConvexUnfolding.Nets.PropW.Separation
public import ConvexUnfolding.Nets.Exterior.ExtAcceptance
public import ConvexUnfolding.Nets.Canonical.Canonical
public import ConvexUnfolding.Nets.Body.Defs
public import ConvexUnfolding.Development.MaskAdapterCorrectness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition W: reduction of `Ext.x2 … e0 = true` to named obligations

Module `ConvexUnfolding.Nets.PropW.X2Reduce`, namespace `ConvexUnfolding.SectionI.PropW`.

CANB's `canonical_extWOfP` (theorem_b/CanonicalExt.lean) leaves the hypothesis
`hX2 : ∀ x src, parse x = some src → Ext.x2 (meshOf (Con.bodyData H x)) (srcN x) CanB.e0 = true`.

* `WComb N` (combinatorial, depends on `N` only): Python `fixed_face_forest` on the canonical mask
  succeeds: `ufTreeParts` returns exactly two parts, with the boundary-face/port conditions of
  `Ext.x2`;
* `WValid m N part` (combinatorial on the body mesh): the open view mesh of `part` is a valid
  mesh and its breadth-first traversal is a valid route (`MeshValid`, `RouteValid`);
* `WGeom m N part` (the analytic content of Proposition W): the view mesh has a glued,
  side-length-preserving, pairwise interior-disjoint development (`MaskAdapter.Geometric` over `ℚ`).

Proved:

* `x2_of_obligations`: `WComb N ∧ (∀ part ∈ parts, WValid ∧ WGeom) → x2 m N e0 = true`
  (in fact for any mask `e`);
* **`geometric_of_separated`**: `WGeom` follows from any glued developing layout `q` together with
  one combination-preserving map `f` (e.g. the similarity `simil` normalising the root edge) and,
  for every ordered pair of distinct faces, one weakly separating line for the images (the
  strict/edge/virtual/box certificates of the design notes Lemma 8, after Lemma 12's
  perturbation), with both images nondegenerate;
* **`propW_of_obligations`**: the CANB hypothesis `hX2` for the frozen body `Con.bodyData H`
  (every `H`), from `WComb` for every `N ≥ 1` and `WValid`/`WGeom` for every valid word and every
  part.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalTreeDevelopment
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
  ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Interface (W srcN meshOf)

/-- The combinatorial half of X2 at the mask `e`: two assemblies with the right ports. -/
def WComb (N : Nat) (e : W) (parts : List (List Nat)) : Prop :=
  ufTreeParts (nFaces N) (fixedL N) (retainedPairs N e)=some parts ∧ parts.length=2 ∧
  partIdx parts 0=partIdx parts 1 ∧ partIdx parts (2*N)=partIdx parts (portOuter N 0) ∧
  partIdx parts 0≠partIdx parts (2*N)

/-- Validity of the open view mesh of one assembly and of its traversal. -/
def WValid (m : Mesh) (N : Nat) (e : W) (part : List Nat) : Prop :=
  MeshValid (viewMesh m N (retainedPairs N e) part).1 ∧
  RouteValid (viewMesh m N (retainedPairs N e) part).1 (viewMesh m N (retainedPairs N e) part).2
    (traversal (viewMesh m N (retainedPairs N e) part).1 (viewMesh m N (retainedPairs N e) part).2)

/-- The analytic half: a non-overlapping development of the view mesh exists. -/
def WGeom (m : Mesh) (N : Nat) (e : W) (part : List Nat) : Prop :=
  Geometric (K:=Rat) (viewMesh m N (retainedPairs N e) part).1 (viewMesh m N (retainedPairs N e) part).2

theorem check_view (m : Mesh) (N : Nat) (e : W) (part : List Nat)
    (hv : WValid m N e part) (hg : WGeom m N e part) :
    MaskAdapter.check (viewMesh m N (retainedPairs N e) part).1 (viewMesh m N (retainedPairs N e) part).2=true :=
  (MaskAdapter.check_correct (K:=Rat) _ _).mpr ⟨hv.1, hv.2, hg⟩

theorem x2_of_obligations (m : Mesh) (N : Nat) (e : W) (parts : List (List Nat))
    (hc : WComb N e parts)
    (hview : ∀ part, part ∈ parts → WValid m N e part ∧ WGeom m N e part) :
    x2 m N e=true := by
  obtain ⟨hp, hl, h01, h2, h0⟩ := hc
  unfold x2
  simp only [hp, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨hl, h01⟩, h2⟩, h0⟩,
    fun part hpart => check_view m N e part (hview part hpart).1 (hview part hpart).2⟩

/-- **Separation certificates give the geometric half.** -/
theorem geometric_of_separated (m : Mesh) (mask : List Bool) (q : Nat → Triangle Rat)
    (hglue : MaskGlued m mask q)
    (hdev : ∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (f : Point Rat → Point Rat) (hf : PreservesCombinations f)
    (hsep : ∀ i j, i<m.faces.length → j<m.faces.length → i≠j →
      ∃ E o : Point Rat, E≠(0,0) ∧ Nondegenerate (mapTriangle f (q i)) ∧
        Nondegenerate (mapTriangle f (q j)) ∧
        side E o (f (q i).a)≤0 ∧ side E o (f (q i).b)≤0 ∧ side E o (f (q i).c)≤0 ∧
        0≤side E o (f (q j).a) ∧ 0≤side E o (f (q j).b) ∧ 0≤side E o (f (q j).c)) :
    Geometric (K:=Rat) m mask := by
  refine ⟨q, hglue, hdev, ?_⟩
  apply pairwise_of_map f hf
  intro i j hi hj hij
  obtain ⟨E, o, hE, hni, hnj, a1, a2, a3, b1, b2, b3⟩ := hsep i j hi hj hij
  exact separated_disjoint E o _ _ hE hni hnj a1 a2 a3 b1 b2 b3

/-- **Proposition W, reduced.** CANB's hypothesis `hX2` of `canonical_extWOfP` for the frozen body
at any coefficient height `H`, from the named obligations. -/
theorem propW_of_obligations (H : W → Nat)
    (h : ∀ x src, BinarySource.parse x=some src → ∃ parts, WComb (srcN x) CanB.e0 parts ∧
      ∀ part, part ∈ parts → WValid (meshOf (Con.bodyData H x)) (srcN x) CanB.e0 part ∧
        WGeom (meshOf (Con.bodyData H x)) (srcN x) CanB.e0 part) :
    ∀ x src, BinarySource.parse x=some src → x2 (meshOf (Con.bodyData H x)) (srcN x) CanB.e0=true := by
  intro x src hx
  obtain ⟨parts, hc, hv⟩ := h x src hx
  exact x2_of_obligations _ _ _ parts hc hv

end ConvexUnfolding.SectionI.PropW
