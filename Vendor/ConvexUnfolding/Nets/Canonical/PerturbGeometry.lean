module

public import ConvexUnfolding.Nets.Canonical.PerturbGradient
public import ConvexUnfolding.Nets.Tables.CanonicalSlotMeaning
public import ConvexUnfolding.Nets.Tables.NominalHinge
public import ConvexUnfolding.Nets.Tables.SlotPropagation

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A bounded checker for the fixed canonical geometry constants

The deliberately generous dyadic constant bounds all triangle corners,
edge vectors, inverse squared edge lengths and inverse face areas. These
are fixed-table checks, independent of the input word and its heights.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionJ.Registered

def geometryBudget : Rat := SectionC.DyadicBounds.power 4096

theorem geometryBudget_one : 1≤geometryBudget := SectionC.DyadicBounds.power_one_le 4096

def canonicalEdge (q i j : Nat) : Q2 := sub2 (canonicalPoint q j) (canonicalPoint q i)

def geometryCheck (q : Nat) : Bool :=
  (List.range 3).all (fun k => decide (n1 (canonicalPoint q k)≤geometryBudget)) &&
  (List.range 3).all (fun i => (List.range 3).all (fun j =>
    decide (n1 (canonicalEdge q i j)≤geometryBudget) &&
    decide ((dot2 (canonicalEdge q i j) (canonicalEdge q i j))⁻¹.abs≤geometryBudget))) &&
  decide ((det2 (canonicalEdge q 0 1) (canonicalEdge q 0 2))⁻¹.abs≤geometryBudget)

theorem geometryCheck_point (q : Nat) (hq : geometryCheck q=true) (k : Nat) (hk : k<3) :
    n1 (canonicalPoint q k)≤geometryBudget := by
  simp only [geometryCheck,Bool.and_eq_true] at hq
  exact of_decide_eq_true (List.all_eq_true.mp hq.1.1 k (List.mem_range.mpr hk))

theorem geometryCheck_edge (q : Nat) (hq : geometryCheck q=true)
    (i j : Nat) (hi : i<3) (hj : j<3) :
    n1 (canonicalEdge q i j)≤geometryBudget ∧
      (dot2 (canonicalEdge q i j) (canonicalEdge q i j))⁻¹.abs≤geometryBudget := by
  simp only [geometryCheck,Bool.and_eq_true] at hq
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hq.1.2 i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using hh

theorem geometryCheck_area (q : Nat) (hq : geometryCheck q=true) :
    (det2 (canonicalEdge q 0 1) (canonicalEdge q 0 2))⁻¹.abs≤geometryBudget := by
  simp only [geometryCheck,Bool.and_eq_true] at hq
  exact of_decide_eq_true hq.2

theorem canonicalPoint_corner (q k : Nat) (hk : k<3) :
    canonicalPoint q k=lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0)
      (corner (lface (layoutOf CanB.footP 1 CanB.e0) q) k) := by
  have h := canonicalPoint_actual q ⟨k,hk⟩
  have he : Labels.labelAt (lface (layoutOf CanB.footP 1 CanB.e0) q) ⟨k,hk⟩=
      corner (lface (layoutOf CanB.footP 1 CanB.e0) q) k := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> rfl
  rw [he] at h
  exact h

theorem canonical_adj_corners (f : Nat) (gab : Nat × Nat × Nat)
    (hm : gab∈adjOf (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) f) :
    ∃ i j, i<3 ∧ j<3 ∧ i≠j ∧
      canonicalPoint f i=lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0) gab.2.1 ∧
      canonicalPoint f j=lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0) gab.2.2 := by
  obtain ⟨h,hh,hlab,hor⟩ := mem_adjOf _ f gab.1 gab.2.1 gab.2.2 hm
  have hc := hinge_corners CanB.footP 1 CanB.e0 CanB.decode_e0 h hh
  have hla := congrArg Prod.fst hlab
  have hlb := congrArg Prod.snd hlab
  have he : ∃ i j, i<3 ∧ j<3 ∧ i≠j ∧
      corner (lface (layoutOf CanB.footP 1 CanB.e0) f) i=gab.2.1 ∧
      corner (lface (layoutOf CanB.footP 1 CanB.e0) f) j=gab.2.2 := by
    rcases hor with ⟨hf,_⟩|⟨hf,_⟩
    · rw [←hf]
      simpa only [hla,hlb] using hc.1
    · rw [←hf]
      simpa only [hla,hlb] using hc.2
  obtain ⟨i,j,hi,hj,hij,ha,hb⟩ := he
  refine ⟨i,j,hi,hj,hij,?_,?_⟩
  · rw [canonicalPoint_corner f i hi,ha]
  · rw [canonicalPoint_corner f j hj,hb]

theorem canonical_adj_edge_ne (f : Nat) (gab : Nat × Nat × Nat)
    (hm : gab∈adjOf (selectedHinges 1 CanB.e0 (layoutOf CanB.footP 1 CanB.e0)) f) :
    dot2
      (sub2 (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0) gab.2.2)
        (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0) gab.2.1))
      (sub2 (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0) gab.2.2)
        (lP CanB.footP 1 (layoutOf CanB.footP 1 CanB.e0) gab.2.1))≠0 := by
  obtain ⟨i,j,hi,hj,hij,ha,hb⟩ := canonical_adj_corners f gab hm
  have hf := (adjOf_both_lt _ (selectedHinges_faces 1 CanB.e0 _) f gab hm).1
  have hd := layout_det_ne CanB.footP 1 CanB.e0 canonical_footprint CanB.decode_e0 f hf
  rw [←ha,←hb,canonicalPoint_corner f i hi,canonicalPoint_corner f j hj]
  exact corner_dot_ne _ _ hd i j hi hj hij

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.canonical_adj_corners
#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.canonical_adj_edge_ne
