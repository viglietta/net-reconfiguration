import Bridge.MixedNormal
import Bridge.MixedPin

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
open Fan Fan.Root Chain Chain.Cuts.FanPath
open CanonicalTreeUnfolding ConnectedDevelopment SectionI.Strong
open GuardErrors MeshGlue

variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

theorem low_protect {c j : Nat} (pair : Lower c j) : protectedPair 4 j := by
  have t : (lowerList 0 ++ lowerList 1).all (fun j => hasBoundary 4 j 0) = true := by
    decide +kernel
  have m : j ∈ lowerList 0 ++ lowerList 1 := by
    unfold Lower at pair
    simp [lowerList]
    omega
  exact .inl (List.all_eq_true.mp t j m)

theorem bottom_list (I : Instance n) : listed I (bottom I) :=
  ColumnFaces.last (Sequence.flags I.problem)

theorem low_contact (ready : Canonical reg mask) {c j : Nat} (pair : Lower c j)
    (h : ¬ Split reg mask (bottom I) j ∨ j = 140) :
    ∃ r, extName j r = c ∧ Attach reg mask (bottom I) c j r := by
  have hc : c < 2 := by unfold Lower at pair; omega
  have hj : j < 1797 := by unfold Lower at pair; omega
  by_cases on : j = 140
  · subst j
    obtain ⟨r,lab⟩ := (low_table pair).1
    refine ⟨r,lab,?_⟩
    have e : bridgeFace (portFor 4) = 140 := by decide +kernel
    rw [← e] at lab ⊢
    exact at_port ready (.inr (.inr rfl)) (by omega) (cap_has _ true hc) lab
  · obtain ⟨r,lt,_,a⟩ := attached (bottom_list I) hj (h.resolve_right on)
    have lab := ((low_table pair).2.2 on).1 r lt
    exact ⟨r,lab,lab ▸ a⟩

theorem low_direction {L : Nat} (fine : Precision I.problem p q L) (ready : Canonical reg mask)
    (qbig : 2000 ≤ q) (fbig : 1200 ≤ f)
    {c j : Nat} (pair : Lower c j) (off : j ≠ 140)
    (h : Paid z (bottom I) j) :
    ∃ E, Slope true E ∧ sideY c E ≤ radius 1800 ∧
      ∀ r, 0 < PropW.side E (Y z j r) (X z (bottom I) c) := by
  have hc : c < 2 := by unfold Lower at pair; omega
  have hj : j < 561 := by unfold Lower at pair; omega
  have a : onFace (bottom I) c := cap_has _ true hc
  have b : onFace (bottom I) (1-c) := cap_has _ true (by omega : 1-c < 2)
  obtain ⟨E,size,sep⟩ := support z h
  obtain ⟨⟨r,lab⟩,_,more⟩ := low_table pair
  obtain ⟨s,w⟩ := (more off).2
  have rc := bound_ext z fine ready fbig hj r
  rw [show SectionJ.Labels.labelAt (F0 j) r = c from lab,roots (by omega : c < 3)] at rc
  have h1 := weak_limit (by rw [size]; exact Rat.le_refl : n1 E ≤ 16) rc
    (x_bound z fine qbig fbig (bottom_list I) b) (sep _ b r)
  have h2 := weak_limit (by rw [size]; exact Rat.le_refl : n1 E ≤ 16) (bound_ext z fine ready fbig hj s)
    (x_bound z fine qbig fbig (bottom_list I) a) (sep _ a s)
  obtain ⟨slope,tilt⟩ := pin hc size w h1 h2
  exact ⟨E,slope,tilt,sep _ a⟩

theorem bottom_rows {L : Nat} (fine : Precision I.problem p q L) (ready : Canonical reg mask)
    (qbig : 2000 ≤ q) (fbig : 1200 ≤ f)
    (routing : Routing.At (reg.full.kept mask) (Sequence.flags I.problem))
    (protect : Protected z) : BottomRows z := by
  intro c j u pair hu shape un
  have hc : c < 2 := by unfold Lower at pair; omega
  have hj : j < 561 := by unfold Lower at pair; omega
  by_cases on : ¬ Split reg mask (bottom I) j ∨ j = 140
  · obtain ⟨r,lab,a⟩ := low_contact ready pair on
    obtain ⟨slope,one,two⟩ := fall_clear hc
    exact marked z fine ready qbig fbig routing hc hj hu un _ slope _ lab
      (lower_source hc shape one two) ((low_table pair).2.1 r lab) a
  have clear : Split reg mask (bottom I) j := Classical.byContradiction (fun h => on (.inl h))
  have off : j ≠ 140 := fun h => on (.inr h)
  have paid : Paid z (bottom I) j := protect 4 j (by decide) hj (low_protect pair) clear
  obtain ⟨E,slope,tilt,sep⟩ := low_direction z fine ready qbig fbig pair off paid
  obtain ⟨one,two⟩ := pin_clear hc slope tilt
  have left := lower_source hc shape one two
  apply actual_axis z hu E
  intro v hv r
  have root : 0 ≤ PropW.side E (X z (bottom I) c) (X z u v) := by
    by_cases m : v = c
    · subst v
      rcases advance z fine qbig routing hc hu hv E slope with same|positive
      · change Same D M mask c u (bottom I) at same
        rw [same_actual z same,det_diff]
        grind only
      · exact Rat.le_of_lt positive
    · exact Rat.le_of_lt (limit_move slope.1
        (x_bound z fine qbig fbig (bottom_list I) (cap_has _ true hc))
        (x_bound z fine qbig fbig hu hv) (left _ hv m))
  have first := sep r
  rw [det_diff] at root first ⊢
  grind only

end
end Bridge.Forward.Mixed
