module

public import ConvexUnfolding.Nets.Canonical.X1Layout
public import ConvexUnfolding.Nets.Canonical.X1Flat

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C (X1 at `e0`): assembly, conditional on the field, the hinge test and the row signs

Proved here (no hypotheses beyond those displayed):

* `FlatE0Checks`: four closed Boolean facts about the flat layout of `e0` (separation core,
  vertex certificates, triangle link, three trees); each evaluates to `true` by compiled `#eval`
  but its kernel check exceeds the shared machine's memory, so it is a hypothesis here;
* `partsE0`: the three-tree facts `PartsE0` of `e0` from the Boolean `PartsOK` (via `allParts_e0`);
* **`x1_e0_of_rows`**: for every valid word `x` with `Con.reference Hc x = some o`,
  `x1 Hc x e0 = true` provided
  (i) the nominal field is defined on every face, (ii) the hinge test of `x1Of` holds, and
  (iii) every one of the 1,075 listed contacts (`candFlat`, kinds 1 and 2; the 778 disjoint
  candidates are trivially accepted) is accepted at first order by the nominal values `valueOf`
  at the reference heights of `o` (read in the one-source labelling).
  and the closed Boolean facts `FlatE0Checks` hold. Everything else of the flat part is proved:
  REF's footprint (`x1_eq_foot`), the N-relabelling, the kernel classification of the 1,853
  candidate pairs (`cand_ok`), orientation (`orient_ok`), and the reductions `flat_classify`,
  `triOf_e0`, `partsE0` from the Boolean facts.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind

/-- The closed Boolean facts about the flat layout of `e0` whose kernel evaluation exceeds the shared
machine's memory: the separation core, the vertex certificates of the six lower trees, EXT's 1797
layout triangles on REF's footprint against the recorded ones, and the three-tree facts. All four
evaluate to `true` by compiled `#eval` (`scripts/eval_flat_checks.lean`, `data/eval_flat_checks.txt`). -/
def FlatE0Checks : Prop := SepCore ∧ VertsOK ∧ TriOK ∧ PartsOK

/-- **The three-tree facts of `e0`** from the closed Boolean `partsB` (via `allParts_e0`). -/
theorem partsE0 (hp : PartsOK) : PartsE0 := by
  have h := hp
  unfold PartsOK partsB at h
  unfold PartsE0
  rw [allParts_e0, roots_fast allV DecodeData.L_all shape_all.1 shape_all.2]
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, fun q hq => h5 q hq⟩

/-! ## 5. Proposition C, conditional on the field, the hinge test and the row signs -/

/-- **Proposition C from (i) the field, (ii) the hinge test, (iii) the 1,075 contact acceptances.** -/
theorem x1_e0_of_rows (Hc : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference Hc x=some o) (hflat : FlatE0Checks)
    (hField : ∀ q, q<1797 → (fieldOf footP (fun v => (Con.refPoint o
      (SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) (un1 v))).z) nuC circumC 1 e0 q).isSome=true)
    (hHinge : hingeOf footP (fun v => (Con.refPoint o
      (SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) (un1 v))).z) nuC circumC 1 e0=true)
    (hacc : ∀ c, c∈candFlat → acceptFirstOrder (expectC (triL c.2.1) (triL c.1) c.2.2.1 c.2.2.2)
      (fun r => det2 r.2.2 (sub2
        (valueOf footP (fun v => (Con.refPoint o (SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) (un1 v))).z)
          nuC circumC 1 e0 c.1 r.2.1)
        (valueOf footP (fun v => (Con.refPoint o (SectionC.FixedGuardConstruction.sourceShift (Interface.srcN x) (un1 v))).z)
          nuC circumC 1 e0 c.2.1 r.1)))=true) :
    x1 Hc x e0=true := by
  rw [x1_eq_foot Hc x src hx o ho e0]
  show x1Of footP _ nuC circumC 1 e0=true
  obtain ⟨hsep, hv, ht, hp⟩ := hflat
  rw [x1Of_eq_core, triOf_e0 hv ht]
  exact x1Core_e0 hsep _ _ _ (partsE0 hp) hField hHinge hacc

end ConvexUnfolding.SectionI.CanB
