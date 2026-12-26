import Bridge.MixedBarrier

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
def riseAxis (c : Nat) : Point Rat := if c = 0 then (-1,-1/2) else (-1,1/2)
def riseCorner (j : Nat) : Fin 3 := if j = 286 then 2 else if j = 143 then 1 else 0

theorem rise_source {c : Nat} (hc : c < 2) {u : Face} (no : ¬ onFace u 2) :
    sourceStrict (riseAxis c) c u := by
  intro v hv ne
  have neq : v ≠ 2 := fun h => no (h ▸ hv)
  by_cases m : 3 ≤ v
  · rw [centre m]
    rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> decide +kernel
  · rcases (show (c=0 ∧ v=1) ∨ (c=1 ∧ v=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem rise_outer {c j : Nat} (pair : Upper c j) :
    Slope false (riseAxis c) ∧ extName j (riseCorner j) = c ∧
    outerStrict (riseAxis c) c j (riseCorner j) := by
  rcases pair with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> unfold Slope outerStrict <;> decide +kernel

theorem outer_step (ready : Canonical reg mask) {e i j : Nat}
    (he : e < 2697) (np : isPortB (E0 e) = false) (kept : CanB.e0.getD e false = true)
    (ij : I0 e = (j,i)) : Adjacent M mask (reg.join.face i) (reg.join.face j) := by
  have hit := (ExteriorRoute.link reg.join e he np).symm
  rw [ij] at hit
  exact edge_adj reg he ((ready e he).trans kept) hit

theorem upper_attach (ready : Canonical reg mask) {c j : Nat} (pair : Upper c j) :
    Attach reg mask (cap (Sequence.flags I.problem) c) c j (riseCorner j) := by
  rcases pair with ⟨rfl,h⟩|⟨rfl,h⟩
  · have port : Attach reg mask (cap (Sequence.flags I.problem) 0) 0 286 2 := by
      rw [show (286:Nat) = bridgeFace (portFor 0) by decide +kernel]
      exact at_port ready (.inl rfl) (by decide) (.inr (.inl rfl)) (by decide +kernel)
    rcases h with rfl|rfl
    · exact port.next (by decide) (by decide)
        (outer_step ready (e:=4) (by decide) (by decide +kernel) (by decide +kernel)
          (by decide +kernel)) (by decide +kernel)
    · exact port
  · have port : Attach reg mask (cap (Sequence.flags I.problem) 1) 1 281 0 := by
      rw [show (281:Nat) = bridgeFace (portFor 1) by decide +kernel]
      exact at_port ready (.inr (.inl rfl)) (by decide) (.inl rfl) (by decide +kernel)
    rcases h with rfl|rfl
    · exact port.next (by decide) (by decide)
        (outer_step ready (e:=16) (by decide) (by decide +kernel) (by decide +kernel)
          (by decide +kernel)) (by decide +kernel)
    · exact port

theorem top_rows {L : Nat} (fine : Precision I.problem p q L) (ready : Canonical reg mask)
    (qbig : 2000 ≤ q) (fbig : 1200 ≤ f)
    (routing : Routing.At (reg.full.kept mask) (Sequence.flags I.problem)) :
    TopRows z := by
  intro c j u pair hu no _ un
  have hc : c < 2 := by unfold Upper at pair; omega
  have hj : j < 561 := by unfold Upper at pair; omega
  obtain ⟨slope,lab,out⟩ := rise_outer pair
  exact marked z fine ready qbig fbig routing hc hj hu un _ slope _ lab
    (rise_source hc no) out (upper_attach ready pair)

end
end Bridge.Forward.Mixed
