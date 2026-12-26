import Bridge.MixedLimit

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts SectionJ.TheoremT
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

theorem fixed_length {n : Nat} (I : Instance n) (u : Nat) (hu : u < 901) :
    n1 (fpPt u) ≤ 4 := by
  have b := GuardBox.outside 0 0 0 0 I u hu
  have eq := (reference 0 0 0 0 I u hu).1
  rw [← eq]
  obtain ⟨x,y,_⟩ := b
  unfold n1 GuardTransfer.xy
  grind only

theorem ideal_edge {n : Nat} (I : Instance n) (j : Nat) (hj : j < 1797) (r s : Fin 3) :
    n1 (sub (corner (ideal j) r) (corner (ideal j) s)) ≤ 16 := by
  have lim (t : Fin 3) : SectionJ.Labels.labelAt (F0 j) t < 901 := by
    have ok := faceOK_at j hj
    change Ext.faceOK j (F0 j) = true at ok
    simp only [Ext.faceOK,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases fin3_cases t with rfl|rfl|rfl
    · exact ok.1.1.1
    · exact ok.1.1.2
    · exact ok.1.2
  have m := table_corner_metric _ _ CanB.e0 canonical_footprint j hj r s
  rw [← nominal_corner_table,← nominal_corner_table,
    literal_corner _ _ canonical_footprint _ hj,literal_corner _ _ canonical_footprint _ hj] at m
  apply n1_le_16_of_sq _ _ m
  apply Rat.le_trans (n1_sub_le _ _)
  have := fixed_length I _ (lim r)
  have := fixed_length I _ (lim s)
  grind only

def Barrier (A B : Row) : Prop :=
  ∃ E, n1 E ≤ 128 ∧ ∀ r s, radius 1854 ≤ side E (A r) (B s)

theorem Barrier.symm {A B : Row} (h : Barrier A B) : Barrier B A := by
  obtain ⟨E,hE,gap⟩ := h
  refine ⟨smul (-1) E,?_,fun r s => ?_⟩
  · simp only [n1,smul,Rat.neg_mul,Rat.one_mul] at *
    simpa only [Rat.abs_neg] using hE
  · have eq : side (smul (-1) E) (B r) (A s) = side E (A s) (B r) := by
      simp only [smul,PropW.side,det,sub]
      grind only
    rw [eq]
    exact gap _ _

theorem single_axis {A B : Row} (strict : Strict A B)
    (inside : ∀ r s, 0 ≤ orient (A r) (A (succ r)) (A s))
    (bound : ∀ r s, n1 (sub (A r) (A s)) ≤ 16)
    (ga : ∀ r, Grid baseDen (A r)) (gb : ∀ r, Grid baseDen (B r)) : Barrier A B := by
  obtain ⟨r,gap⟩ := strict
  let E := sub (A r) (A (succ r))
  refine ⟨E,Rat.le_trans (bound _ _) (by decide),fun i j => ?_⟩
  have pos : 0 < side E (A i) (B j) := by
    have := inside r i
    have := gap j
    simp only [PropW.side,E,det,sub,orient] at *
    grind only
  exact Rat.le_trans (by decide +kernel : radius 1854 ≤ 1/(baseDen*baseDen))
    (det_gap base_pos (grid_sub (ga r) (ga (succ r))) (grid_sub (gb j) (ga i)) pos)

theorem separate {n : Nat} (I : Instance n) (a j : Nat) (ha : a < 5) (hj : j < 1797)
    (apart : commonRoot (shape a) (F0 j) = false) :
    Barrier (sample a) (corner (ideal j)) := by
  rcases lookup a j ha hj apart with h|h
  · exact single_axis h (inside_limit a ha) (edge_limit a ha) (fun _ => grid_limit _)
      (grid_ideal j hj)
  · exact (single_axis h (cyclic_inside _ (ideal_positive j hj)) (ideal_edge I j hj)
      (grid_ideal j hj) (fun _ => grid_limit _)).symm

end
end Bridge.Forward.Mixed
