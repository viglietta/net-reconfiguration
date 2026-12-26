module

public import ConvexUnfolding.Nets.Fibers.MaskDecodeFacts

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# AMB Lemma 4.3 for the cut relation of a decoded mask

`desc_mask`: `L43R.lemma43_mesh_rev` instantiated with `K = MC.Kmask N m`, `Src = MC.Src N`,
`own = MC.ownM o`, `SrcEdge = MC.SrcEdge N`. Every neighbour/data hypothesis is discharged
(`MC.hXsrc_of`, `MC.hS_of`, `BC.hKC_of`, `MD.hKX_of`, `MD.hKH_of`, `MD.hreq_of`). What remains as
hypotheses: the three-root cut and owner word of the source word (Lemma 3.5/3.7 and the `ownerWord_exists`, available from `ua_of_parts`' chain), D1 via `decode`, `huniq` (D4 at `C_c`),
and the H1 consequences `hfree`, `hreach`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.DM

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Fib.G4 ConvexUnfolding.SectionI.Fib.L43 ConvexUnfolding.SectionI.Fib.MC

/-- **Lemma 4.3 for a decoded mask.** -/
theorem desc_mask (N : Nat) (m : List Bool) (o : List Nat) (c y : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (h3 : ThreeRootCut N (srcPart (3*N) (srcPos N) m)) (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o)
    (hdec : ExteriorDecode.decode N (extPart 2697 (extPos N) m) = true)
    (huniq : ∀ v v', Kmask N m (baseOf c) v → Kmask N m (baseOf c) v' → v' = v)
    (hpar : Kmask N m c y) (hfree : ∀ w, Desc (Kmask N m) c y w → stopB w = false)
    (hreach : ∃ r, stopB r = true ∧ Reach (Kmask N m) c r) :
    y ∈ candidates c ∧
    ∀ w, Desc (Kmask N m) c y w →
      w = c ∨ (Src N w ∧ ownM o w = c) ∨ w = baseOf c ∨ isHelper (guardOf c) w = true := by
  have hc3 : c < 3 := by omega
  refine L43R.lemma43_mesh_rev (Kmask N m) (Kmask_symm N m) c y hc (Src N) (ownM o) (SrcEdge N)
    (MD.hKX_of N m c hc) (MD.hKH_of N m c hc) (MD.hreq_of N m c hc3 (MD.D1_of_decode N _ hdec))
    (hXsrc_of N m o h3 ho c hc3) (hS_of N m o h3 ho c) (BC.hKC_of N m c hc) huniq ?_ hpar hfree hreach
  intro v hv
  unfold Src at hv
  unfold stopB
  have : ¬ (v ≤ 9) := by omega
  simp [this]

end ConvexUnfolding.SectionI.Fib.DM
