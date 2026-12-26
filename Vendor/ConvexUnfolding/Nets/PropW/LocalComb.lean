module

public import ConvexUnfolding.Nets.PropW.LocalCert

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `WComb` for every valid input: the canonical assemblies (combinatorial part of Proposition W)

Module `ConvexUnfolding.Nets.PropW.LocalComb`, namespace `ConvexUnfolding.SectionI.PropW.LocalComb`.

From `uf_local` (module `ConvexUnfolding.Nets.PropW.LocalCert`) and EXT's relabelling (`fixedL_eq`, `retainedPairs_local`,
`ufTreeParts_relabel`, `partIdx_relabel`):

* `partIdx_loc`, `loc_checks`: the boundary-face/port conditions on the local side;
* **`wcomb`**: `WComb N e0 (partsN N)` for every `N ≥ 1`, with `partsN N = partsLoc.map (map (phiN N))`;
* **`wcomb_valid`**: `WComb (srcN x) e0 (partsN (srcN x))` for every valid word `x`;
* **`part_count`**: in each canonical part, the retained pairs with both faces in the part number
  one less than the faces of the part (per-part forest count, used for `WValid`).

Nothing geometric is proved here.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.LocalComb

open ConvexUnfolding.SectionI.PropW.TreeCert
open ConvexUnfolding.SectionI.PropW.LocalData
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.CanB (e0 e0Mask)
open ConvexUnfolding.SectionI.Interface (W srcN srcN_of_parse)

theorem contains_partR (r a : Nat) : (partR r).contains a=(decide (a<1800) && Lf a==r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [partR, List.contains_iff_mem, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]

theorem partIdx_loc (f : Nat) (hf : f<1800) :
    partIdx partsLoc f=if Lf f=0 then 0 else if Lf f=2 then 1 else 2 := by
  unfold partIdx
  simp only [partsLoc, List.findIdx_cons, List.findIdx_nil, contains_partR, hf, decide_true,
    Bool.true_and, beq_iff_eq]
  by_cases h0 : Lf f=0
  · simp [h0]
  · by_cases h2 : Lf f=2
    · simp [h2]
    · simp [h0, h2]

theorem Lf_vals : Lf 0=0 ∧ Lf 1=0 ∧ Lf 2=2 ∧ Lf ((I0 0).1+3)=2 ∧ (I0 0).1+3<1800 := by decide +kernel

theorem loc_checks : partIdx partsLoc 0=partIdx partsLoc 1 ∧
    partIdx partsLoc 2=partIdx partsLoc ((I0 0).1+3) ∧ partIdx partsLoc 0≠partIdx partsLoc 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := Lf_vals
  rw [partIdx_loc 0 (by decide), partIdx_loc 1 (by decide), partIdx_loc 2 (by decide),
    partIdx_loc _ h4, h0, h1, h2, h3]
  decide

/-! ### `WComb` for every `N ≥ 1` -/

/-- The canonical assemblies of the body with `N` sources. -/
def partsN (N : Nat) : List (List Nat) := partsLoc.map (List.map (phiN N))

theorem uf_N (N : Nat) (hN : 1≤N) :
    ufTreeParts (nFaces N) (fixedL N) (retainedPairs N e0)=some (partsN N) := by
  rw [fixedL_eq N hN, retainedPairs_local N hN,
    ufTreeParts_relabel (phiN N) (phiN_mono N hN) 1800 (nFaces N) (phiN_lt N) (List.range 1800)
      (fun v hv => List.mem_range.mp hv) (localPairs e0) (localPairs_lt e0), uf_local]
  rfl

theorem portOuter_eq (N : Nat) (hN : 1≤N) : portOuter N 0=phiN N ((I0 0).1+3) := by
  show (extEnds N (port N 0)).2=_
  rw [extEnds_port N 0 hN (by decide), phiN_add3]
  rfl

/-- **`WComb` at the canonical mask, for every `N ≥ 1`.** -/
theorem wcomb (N : Nat) (hN : 1≤N) : ConvexUnfolding.SectionI.PropW.WComb N e0 (partsN N) := by
  have hmono := phiN_mono N hN
  obtain ⟨c1, c2, c3⟩ := loc_checks
  have h0 := partIdx_relabel (phiN N) hmono partsLoc 0
  have h1 := partIdx_relabel (phiN N) hmono partsLoc 1
  have h2 := partIdx_relabel (phiN N) hmono partsLoc 2
  have h3 := partIdx_relabel (phiN N) hmono partsLoc ((I0 0).1+3)
  rw [phiN_zero] at h0
  rw [phiN_one] at h1
  rw [phiN_two] at h2
  rw [← portOuter_eq N hN] at h3
  refine ⟨uf_N N hN, by rw [partsN, List.length_map]; rfl, ?_, ?_, ?_⟩
  · show partIdx (partsLoc.map (List.map (phiN N))) 0=partIdx (partsLoc.map (List.map (phiN N))) 1
    rw [h0, h1]; exact c1
  · show partIdx (partsLoc.map (List.map (phiN N))) (2*N)=
      partIdx (partsLoc.map (List.map (phiN N))) (portOuter N 0)
    rw [h2, h3]; exact c2
  · show partIdx (partsLoc.map (List.map (phiN N))) 0≠partIdx (partsLoc.map (List.map (phiN N))) (2*N)
    rw [h0, h2]; exact c3

theorem srcN_pos (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) : 1≤srcN x := by
  rw [srcN_of_parse hx]; exact ConvexUnfolding.SectionH.CountingExterior.ExteriorCount.nSrc_pos x src hx

/-- **Goal (1): `WComb` for every valid input.** -/
theorem wcomb_valid (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    ConvexUnfolding.SectionI.PropW.WComb (srcN x) e0 (partsN (srcN x)) :=
  wcomb (srcN x) (srcN_pos x src hx)

/-! ### The per-part forest count -/

theorem count_loc (r : Nat) (hr : r=0 ∨ r=2) :
    ((localPairs e0).filter (fun p => (partR r).contains p.1 && (partR r).contains p.2)).length+1=
      (partR r).length := by
  obtain ⟨_, _, hes, _, _, h0, h2⟩ := cert_parts
  rw [localPairs_fast, localFast_eq]
  have hf : Ec.flatten.filter (fun p => (partR r).contains p.1 && (partR r).contains p.2)=
      Ec.flatten.filter (fun p => Lf p.1==r) := by
    apply List.filter_congr
    intro p hp
    obtain ⟨h1, h2, he⟩ := hes p hp
    rw [contains_partR, contains_partR, he]
    simp [h1, h2]
  rw [hf]
  rcases hr with rfl|rfl
  · exact h0
  · exact h2

theorem contains_map_inj (φ : Nat → Nat) (hinj : ∀ a b, φ a=φ b → a=b) (l : List Nat) (a : Nat) :
    (l.map φ).contains (φ a)=l.contains a := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨b, hb, he⟩ => hinj _ _ he ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-- **Per-part forest count** for the canonical assemblies of the body with `N` sources. -/
theorem part_count (N : Nat) (hN : 1≤N) (part : List Nat) (hp : part∈partsN N) :
    ((retainedPairs N e0).filter (fun q => part.contains q.1 && part.contains q.2)).length+1=part.length := by
  have hinj : ∀ a b, phiN N a=phiN N b → a=b := fun a b h => phi_inj (phiN N) (phiN_mono N hN) h
  have hr : ∃ r, (r=0 ∨ r=2) ∧ part=(partR r).map (phiN N) := by
    simp only [partsN, partsLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h|h
    · exact ⟨0, Or.inl rfl, h⟩
    · exact ⟨2, Or.inr rfl, h⟩
  obtain ⟨r, hr, hpr⟩ := hr
  rw [hpr, retainedPairs_local N hN, List.filter_map, List.length_map, List.length_map, ← count_loc r hr]
  rw [List.filter_congr (q := fun p => (partR r).contains p.1 && (partR r).contains p.2)
    (fun p _ => by simp only [Function.comp, contains_map_inj (phiN N) hinj])]

end ConvexUnfolding.SectionI.PropW.LocalComb
