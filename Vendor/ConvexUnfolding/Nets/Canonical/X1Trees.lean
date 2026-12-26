module

public import ConvexUnfolding.Nets.Canonical.DecodeE0
public import ConvexUnfolding.Nets.Exterior.DecodePython
public import ConvexUnfolding.Nets.Exterior.CrossAssembly

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, item (e): EXT's union-find parts of `e0` from CANB's label certificates

Direct kernel evaluation of EXT's `ufTreeParts` at `e0` runs out of memory (> 4 GB; snapshots in
`failed/scratch_mem_partsB_*`). Instead:

* `ufTreeParts_labels` (generic, every mask `e`, every vertex set `V` below 1797): if the labels of the selection are a certified block list `L` and `treeParts` succeeds, then the
  Python union-find parts are `partsFast V L (roots …)`: one part per root, the vertices with the
  root's label (EXT's `uf_some_label`, `minima_congr`, `roots_eq_minima`, `treeParts_eq_uf`);
* `allParts_e0`, `lowParts_e0`: the three trees and the six lower trees of `e0` in this fast form,
  from CANB's certificates `tp_all`, `tp_low`, `roots_low` (`DecodeData*`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.ExteriorTest.DecodePython (sel_in allV_lt lowerV_lt)

/-- One part per root `f`: the vertices of `V` whose certified label is `f`'s. -/
def partsFast (V : Nat → Bool) (L : List (List Nat)) (rts : List Nat) : List (List Nat) :=
  rts.map (fun f => ((List.range 1797).filter V).filter (fun g => lk 64 L 0 g==lk 64 L 0 f))

theorem lab_lk (L : List (List Nat)) (hs : shapeOK L=true) (hlen : L.flatten.length=1797) (q : Nat) (hq : q<1797) :
    labAt L.flatten q=lk 64 L 0 q := by
  unfold labAt
  rw [← flatten_getD L hs 0 q, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  rfl

/-- **Python's union-find parts from the label certificate.** -/
theorem ufTreeParts_labels (V : Nat → Bool) (hV : ∀ q, V q=true → q<1797) (e : List Bool)
    (L : List (List Nat)) (hs : shapeOK L=true) (hlen : L.flatten.length=1797)
    (hL : labels 1797 (selEdges 1 e V)=L.flatten) (k : Nat) (htp : treeParts 1797 V (selEdges 1 e V)=some k) :
    (ufTreeParts 1797 ((List.range 1797).filter V) (selEdges 1 e V)).getD []=partsFast V L (roots 1797 V L.flatten) := by
  have hes := sel_in e V hV
  have hes2 : ∀ p, p∈selEdges 1 e V → p.1<1797 ∧ p.2<1797 := fun p hp => ⟨(hes p hp).1, (hes p hp).2.1⟩
  have h1 := treeParts_eq_uf 1797 V (selEdges 1 e V) hes
  rw [htp] at h1
  have hVl : ∀ u, u∈(List.range 1797).filter V → u<1797 := fun u hu => List.mem_range.mp (List.mem_filter.mp hu).1
  unfold ufTreeParts at h1 ⊢
  cases hr : ufRun (List.range 1797) (selEdges 1 e V) with
  | none => rw [hr] at h1; simp at h1
  | some rep =>
    simp only [Option.map_some, Option.getD_some]
    unfold ufGroups partsFast
    have hlab := uf_some_label 1797 _ hes2 rep hr
    rw [minima_congr (ufFind rep) (labAt (labels 1797 (selEdges 1 e V))) _
      (fun u v hu hv => hlab u v (hVl u hu) (hVl v hv)), ← roots_eq_minima 1797 V _ hes, hL]
    apply List.map_congr_left
    intro f hf
    have hf' : f<1797 := List.mem_range.mp (List.mem_filter.mp hf).1
    apply List.filter_congr
    intro g hg
    have hg' := hVl g hg
    have hiff : ufFind rep g=ufFind rep f ↔ lk 64 L 0 g=lk 64 L 0 f := by
      rw [hlab g f hg' hf', hL, lab_lk L hs hlen g hg', lab_lk L hs hlen f hf']
    cases h : (ufFind rep g==ufFind rep f) <;> cases h' : (lk 64 L 0 g==lk 64 L 0 f) <;> try rfl
    · exact absurd (hiff.mpr (beq_iff_eq.mp h')) (by simpa using h)
    · exact absurd (hiff.mp (beq_iff_eq.mp h)) (by simpa using h')

theorem shape_all : shapeOK DecodeData.L_all=true ∧ DecodeData.L_all.flatten.length=1797 := by decide +kernel
theorem shape_low : shapeOK DecodeData.L_low=true ∧ DecodeData.L_low.flatten.length=1797 := by decide +kernel

/-- The three trees of `e0` (Python `tree_parts` on all faces), in fast form. -/
theorem allParts_e0 : (ufTreeParts 1797 allList (selEdges 1 e0 allV)).getD []=
    partsFast allV DecodeData.L_all (roots 1797 allV DecodeData.L_all.flatten) :=
  ufTreeParts_labels allV allV_lt e0 DecodeData.L_all shape_all.1 shape_all.2 DecodeData.tp_all.1 3 DecodeData.tp_all.2

/-- The six lower trees of `e0`, in fast form. -/
theorem lowParts_e0 : lowerParts 1 e0=partsFast lowerV DecodeData.L_low [561,562,837,838,1248,1249] := by
  unfold lowerParts
  rw [← roots_low]
  exact ufTreeParts_labels lowerV lowerV_lt e0 DecodeData.L_low shape_low.1 shape_low.2 DecodeData.tp_low.1 6
    DecodeData.tp_low.2

end ConvexUnfolding.SectionI.CanB
