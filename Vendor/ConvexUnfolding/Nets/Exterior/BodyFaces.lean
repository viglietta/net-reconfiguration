module

public import ConvexUnfolding.Nets.Canonical.ConBody
public import ConvexUnfolding.Nets.Exterior.ExtAcceptance

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The constructor body's face order is the order used by `x2`

`x2` reads actual face indices as positions in
`sortedFaces N` (sorted label triples of the `fullFaces N`, sorted lexicographically;
Python `face_order_map`). This module proves that this is exactly the facet order of the frozen
constructor body, for every coefficient height `H` and every valid source word:

* `bodyFaces`: `BinaryTarget.faceLabels (Con.bodyData H x) = (sortedFaces (srcN x)).map toFL`;
* `actIdx_body`: for every face `f` of `fullFaces (srcN x)`, the position of its sorted label in
  the body's facet list is `actIdx (srcN x) f`.

Uses CANB's `spliceLabels_perm`/`faceLabels_bodyData_perm` (CON's facets are a permutation of
`fullFaces N`) and CON's `physicalBody_spec` (the records are sorted by `labelLE`). The sorted
list is unique because `labelLE` is antisymmetric.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Interface (W srcN)

def toFL (t : Tri) : BinaryTarget.FacetLabel := ⟨t.1, t.2.1, t.2.2⟩

theorem sortLabel_eq (q : Tri) : Con.sortLabel q=toFL (sortTri q) := rfl

theorem toFL_inj (a b : Tri) (h : toFL a=toFL b) : a=b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [toFL, BinaryTarget.FacetLabel.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem labelLE_toFL (a b : Tri) : Con.labelLE (toFL a) (toFL b)=lexLe3 a b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [Con.labelLE, toFL, lexLe3]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem lexLe3_trans (a b c : Tri) (h1 : lexLe3 a b=true) (h2 : lexLe3 b c=true) : lexLe3 a c=true := by
  simp only [lexLe3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

theorem lexLe3_total (a b : Tri) : (lexLe3 a b || lexLe3 b a)=true := by
  simp only [lexLe3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

theorem labelLE_antisymm (a b : BinaryTarget.FacetLabel) (h1 : Con.labelLE a b=true)
    (h2 : Con.labelLE b a=true) : a=b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have h1 := of_decide_eq_true h1
  have h2 := of_decide_eq_true h2
  dsimp only at h1 h2
  have e1 : a1=b1 := by omega
  have e2 : a2=b2 := by omega
  have e3 : a3=b3 := by omega
  subst e1 e2 e3; rfl

/-- **The facet labels of the constructor body are `sortedFaces (srcN x)`, in order.** -/
theorem bodyFaces (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    BinaryTarget.faceLabels (Con.bodyData H x)=(sortedFaces (srcN x)).map toFL := by
  obtain ⟨o, hr, _⟩ := Con.reference_spec H x src hx
  obtain ⟨_, _, _, _, _, _, hsorted, _, _, _⟩ := Con.physicalBody_spec H x src hx o hr
  have hperm := ConvexUnfolding.SectionI.CanB.faceLabels_bodyData_perm H x src hx
  have hL : BinaryTarget.faceLabels (Con.bodyData H x)=(Con.physicalBody H x).faces.map Prod.fst := by
    unfold Con.bodyData; exact ConvexUnfolding.SectionI.CanB.faceLabels_data _
  apply List.Perm.eq_of_pairwise (le := fun a b => Con.labelLE a b=true)
  · intro a b _ _ h1 h2; exact labelLE_antisymm a b h1 h2
  · rw [hL, List.pairwise_map]; exact hsorted
  · rw [List.pairwise_map]
    exact (List.pairwise_mergeSort lexLe3_trans lexLe3_total _).imp (fun {a b} h => by rw [labelLE_toFL]; exact h)
  · refine hperm.trans ?_
    unfold sortedFaces
    rw [show (fullFaces (srcN x)).map Con.sortLabel=((fullFaces (srcN x)).map sortTri).map toFL by
      rw [List.map_map]; rfl]
    exact ((List.mergeSort_perm _ _).map toFL).symm

theorem idxOf_map_toFL (l : List Tri) (t : Tri) : (l.map toFL).idxOf (toFL t)=l.idxOf t :=
  idxOf_map_inj toFL toFL_inj t l

/-- **Python `face_order_map` = `actIdx`** for the constructor body. -/
theorem actIdx_body (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (f : Nat) :
    (BinaryTarget.faceLabels (Con.bodyData H x)).idxOf (Con.sortLabel ((fullFaces (srcN x)).getD f (0,0,0)))=
      actIdx (srcN x) f := by
  rw [bodyFaces H x src hx, sortLabel_eq, idxOf_map_toFL]; rfl

end ConvexUnfolding.SectionI.Ext
