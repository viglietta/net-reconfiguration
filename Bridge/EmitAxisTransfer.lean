import Bridge.EmitGridMargin

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Ext SectionI.PropW SectionI.TheoremT
open SectionI.Fib.FwdK SectionI.Fib.FwdB SectionI.Fib.H2W
open SectionJ.TheoremT.SourcePhase SectionK.ExteriorSAT SectionK.ExteriorGrid
open SectionK.ExteriorOverlap SectionC.DyadicBounds SingleCut
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 14000

theorem admissible (w : Wt) (hw : w ∈ U3) : AdmW 4 w := by
  obtain ⟨i,rfl⟩ := unitAt_surj _ hw
  rcases fin3_cases i with rfl|rfl|rfl <;> unfold AdmW Bary <;> decide +kernel

theorem transfer_axis {F i j : Nat} {X L : Nat → Triangle Rat} {U : Nat → Fin 3 → Point Rat}
    {cost d r : Rat} (bound : CorTF F X L U (AdmW 4) cost cost)
    (hi : i < F) (hj : j < F) (small : cost < d) (rate : cost < r)
    (ccw : Counterclockwise (L i)) (paid : d ≤ orient (L i).a (L i).b (L i).c)
    (cert : CertAny L U (AdmW 4) i j d r) : Drawing.Apart (X i) (X j) := by
  have hX : 0 < orient (X i).a (X i).b (X i).c := by
    have h0 := admissible e0 (by simp [U3])
    have h1 := admissible e1 (by simp [U3])
    have h2 := admissible e2 (by simp [U3])
    have lt : cost < Dval L i i e0 e1 e2 := by
      rw [dval_orient,carry_e0,carry_e1,carry_e2]
      grind only
    have s := bound.1 i i e0 e1 e2 hi hi h0 h1 h2 lt
    rwa [dval_orient,carry_e0,carry_e1,carry_e2] at s
  obtain ⟨a,b,sg,ha,hb,aa,ab,sign,rows⟩ := cert
  let x := carry (X i) a
  let y := carry (X i) b
  have rhs (w : Fin 3) : 0 < sg*orient x y (corner (X j) w) := by
    have u := unitAt_mem w
    have h := compOK_transfer _ _ _ _ _ _ _ bound i j hi hj a b (unitAt w) aa ab
      (admissible _ u) sg d r sign small rate (rows.1 _ u)
    rw [dval_orient,unitAt_carry] at h
    exact h
  have lhs (w : Fin 3) : sg*orient x y (corner (X i) w) ≤ 0 := by
    have u := unitAt_mem w
    have h := rows.2 _ u
    rw [dval_self L i a b _ ha hb (bary_U3 _ u)] at h
    have neg : sg*bdet a b (unitAt w) ≤ 0 := by
      apply Classical.byContradiction
      intro no
      have := Rat.mul_pos (show 0 < sg*bdet a b (unitAt w) by grind only) ccw
      grind only
    have := Rat.mul_nonneg (show 0 ≤ -(sg*bdet a b (unitAt w)) by grind only)
      (Rat.le_of_lt hX)
    rw [← unitAt_carry (X i) w]
    unfold x y
    rw [← dval_orient,dval_self X i a b _ ha hb (bary_U3 _ u)]
    grind only
  apply nine (smul sg (sub y x))
  intro v w
  have expr : side (smul sg (sub y x)) (corner (X i) v) (corner (X j) w) =
      sg * orient x y (corner (X j) w) - sg * orient x y (corner (X i) v) := by
    unfold side det smul sub orient
    grind only
  rw [expr]
  have := rhs w
  have := lhs v
  grind only

namespace Scene
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

theorem pay {L i j : Nat} {d : Rat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) (hi : i < 1797) (hj : j < 1797)
    (small : CornerBounds.loss (GuardErrors.t k) z.B < radius 1854)
    (rate : CornerBounds.loss (GuardErrors.t k) z.B < d)
    (cert : CertAny ideal z.localSpeed (AdmW 4) i j (radius 1854) d) :
    Drawing.Apart (z.actual (reg.join.face i)) (z.actual (reg.join.face j)) := by
  apply z.local_apart
  refine transfer_axis (CornerBounds.uniform (z.local_bound fine ready) z.small)
    hi hj small rate (ideal_positive i hi) ?_ cert
  have grid (s : Triangle Rat) (h : ∀ r, Grid latticeDen (corner s r))
      (ccw : Counterclockwise s) : radius 1854 ≤ orient s.a s.b s.c :=
    grid_margin _ _ _ (h 0) (h 1) (h 2) ccw
  exact grid _ (ideal_grid i hi) (ideal_positive i hi)

end Scene
end
end Bridge.Forward
