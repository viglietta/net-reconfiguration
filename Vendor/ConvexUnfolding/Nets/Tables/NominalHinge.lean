module

public import ConvexUnfolding.Nets.Tables.FieldPhase
public import ConvexUnfolding.Nets.Tables.FieldCanonical
public import ConvexUnfolding.Nets.Canonical.X1Layout
public import ConvexUnfolding.Nets.Canonical.DecodeE0

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Actual nominal hinge agreement and the canonical hinge check

This lifts actual propagated endpoint agreement through the actual nominal
component selection and source-phase correction. The canonical hinge Boolean
is proved uniformly in the height function and source-phase parameters.
It does not identify the three component gauges with a full source-face field.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

/-- Actual nominal coefficients agree on both points of every retained hinge. -/
theorem fieldOf_hinge (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (e : List Bool) (hP : FootprintAt P N) (hd : decode N e=true)
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈selectedHinges N e (layoutOf P N e))
    (hs : (fieldOf P H nu O N e h.1).isSome=true) :
    fieldAt P H N (layoutOf P N e) h.2.1 ((fieldOf P H nu O N e h.2.1).getD (0,(0,0)))
        (lP P N (layoutOf P N e) h.2.2.1)=
      fieldAt P H N (layoutOf P N e) h.1 ((fieldOf P H nu O N e h.1).getD (0,(0,0)))
        (lP P N (layoutOf P N e) h.2.2.1) ∧
    fieldAt P H N (layoutOf P N e) h.2.1 ((fieldOf P H nu O N e h.2.1).getD (0,(0,0)))
        (lP P N (layoutOf P N e) h.2.2.2)=
      fieldAt P H N (layoutOf P N e) h.1 ((fieldOf P H nu O N e h.1).getD (0,(0,0)))
        (lP P N (layoutOf P N e) h.2.2.2) := by
  let L := layoutOf P N e
  let sel := selectedHinges N e L
  let bs := [0,1,2].map (fun c => (I0 (portIdx c)).1)
  let prop := propagate P H N L sel
  let comps := [0,1,2].map (fun i => prop (bs.getD i 0))
  let ph := sourcePhases (lP P N L) nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)
  let off := fun i => sub2 (ph.getD i (0,(0,0))).2 (capS P H N L (bs.getD i 0) (lP P N L i))
  have heq : ∀ q, fieldOf P H nu O N e q=shiftedPick comps ph off q := fun _ => rfl
  have hc : ∀ i, i<3 → comps.getD i []=prop (bs.getD i 0) :=
    fun i hi => three_map_getD (fun j => prop (bs.getD j 0)) [] i hi
  have hdom : ∀ i, i<3 → ((comps.getD i []).getD h.1 none).isSome=
      ((comps.getD i []).getD h.2.1 none).isSome := by
    intro i hi
    rw [hc i hi]
    exact propagate_hinge_domain P H N L sel (bs.getD i 0)
      (selectedHinges_faces N e L) (port_root_lt i) h hm
  obtain ⟨i,ff,fg,hi,hff,hfg,hf,hg⟩ := shiftedPick_joint comps ph off h.1 h.2.1 hdom
    (by rw [← heq]; exact hs)
  rw [hc i hi] at hff hfg
  have hh := x1_retained_fields P H N e hP hd i h hm ff fg hff hfg
  rw [heq h.1,heq h.2.1,hf,hg]
  simp only [Option.getD_some]
  exact ⟨fieldAt_common_shift P H N L h.1 h.2.1 ff fg (ph.getD i (0,(0,0))).1 (off i)
      (lP P N L h.2.2.1) hh.1,
    fieldAt_common_shift P H N L h.1 h.2.1 ff fg (ph.getD i (0,(0,0))).1 (off i)
      (lP P N L h.2.2.2) hh.2⟩

theorem corner_mem_triList (t : Nat × Nat × Nat) (k : Nat) (hk : k<3) :
    HGT.corner t k∈triList t := by
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
    simp [HGT.corner,triList]

theorem getD_idxOf_member (xs : List Nat) (v d : Nat) (hv : v∈xs) :
    xs.getD (xs.idxOf v) d=v := by
  have hi := List.idxOf_lt_length_of_mem hv
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact List.getElem_idxOf hi

/-- The nominal hinge Boolean follows from actual face coverage. -/
theorem nominal_hinge_of_coverage (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (e : List Bool) (hP : FootprintAt P N) (hd : decode N e=true)
    (hs : ∀ q, q<1797 → (fieldOf P H nu O N e q).isSome=true) :
    hingeOf P H nu O N e=true := by
  unfold hingeOf
  apply List.all_eq_true.mpr
  intro h hm
  have hh := fieldOf_hinge P H nu O N e hP hd h hm
    (hs h.1 (selectedHinges_faces N e _ h hm).1)
  obtain ⟨⟨i,j,hi,hj,_,ha,hb⟩,⟨i',j',hi',hj',_,ha',hb'⟩⟩ := hinge_corners P N e hd h hm
  apply List.all_eq_true.mpr
  intro v hv
  have hv' : v=h.2.2.1 ∨ v=h.2.2.2 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hv
  have hmf : v∈triList (lface (layoutOf P N e) h.1) := by
    rcases hv' with rfl|rfl
    · rw [← ha]; exact corner_mem_triList _ i hi
    · rw [← hb]; exact corner_mem_triList _ j hj
  have hmg : v∈triList (lface (layoutOf P N e) h.2.1) := by
    rcases hv' with rfl|rfl
    · rw [← ha']; exact corner_mem_triList _ i' hi'
    · rw [← hb']; exact corner_mem_triList _ j' hj'
  apply beq_iff_eq.mpr
  unfold valueOf
  rw [getD_idxOf_member _ v 0 hmf,getD_idxOf_member _ v 0 hmg]
  rcases hv' with rfl|rfl
  · exact hh.1.symm
  · exact hh.2.symm

/-- The canonical one-source point function is exactly the certified footprint. -/
theorem canonical_footprint : FootprintAt footP 1 := by
  intro w hw
  have hu : un1 (SectionC.FixedGuardConstruction.sourceShift 1 w)=w := by
    unfold un1 SectionC.FixedGuardConstruction.sourceShift
    split <;> (try split) <;> omega
  change Con.RefSem.footTable (un1 (SectionC.FixedGuardConstruction.sourceShift 1 w))=fpPt w
  rw [hu]
  exact footTable_eq_fpPt w hw

/-- The exact canonical X1 hinge premise, with no height or input hypotheses. -/
theorem canonical_nominal_hinge (H : Nat → Rat) (nu : Rat) (O : Q2) :
    hingeOf footP H nu O 1 e0=true :=
  nominal_hinge_of_coverage footP H nu O 1 e0 canonical_footprint decode_e0
    (canonical_field_defined footP H nu O 1)

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.fieldOf_hinge
#print axioms ConvexUnfolding.SectionJ.Registered.canonical_nominal_hinge
