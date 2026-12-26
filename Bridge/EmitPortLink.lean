import Bridge.EmitRootFlux
import Bridge.EmitStrain

namespace Bridge.Forward.Fan
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.Hol SectionI.H1Cert
open SingleCut Chain Chain.Cuts ColumnFaces
open Chain.Patch (dart)
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 550000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q L H C A k f : Nat} {mask : List Bool}
    (s : Scene I reg p q H C A k f mask)
open SectionI.Ext SectionI.Fib SectionJ.Registered SectionJ.TheoremT
open SectionJ.TheoremT.SourcePhase SectionK.ExteriorGrid
open SectionH.CountingExterior.ExteriorMesh SectionH.CountingExterior.ExteriorDecode
open RationalTreeDevelopment CanonicalTreeUnfolding ConnectedDevelopment
variable {c v : Nat} {l : Fin 3}

theorem root_labels (hc : c < 3) :
    SectionJ.Labels.labelAt (F0 (bridgeFace c)) 0 = c ∧
    SectionJ.Labels.labelAt (F0 (bridgeFace c)) 2 = FanPath.start c := by
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem flat_root (I : Instance n) (p q H : Nat) (hv : v < 3) :
    (GuardReady.chart I p q H (fixed I.problem v)).z = 0 := by
  rw [fixed_small I.problem hv,GuardReady.chart,points,Chain.Patch.positions,
    ite_eq_left (by omega : v < 3+Padded.count I.problem)]
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl
  · rw [Chain.Patch.left]; rfl
  · rw [Chain.Patch.right]; rfl
  · rfl

theorem port_label (hc : c < 3)
    (label : SectionJ.Labels.labelAt (F0 (bridgeFace c)) l = v) :
    corner (ideal (bridgeFace c)) l = fpPt v := by
  have hu : bridgeFace c < 561 := port_faces_upper c hc
  rw [ideal,upper_nominal_corner _ _ _ _ hu,literal_corner _ _ canonical_footprint _
    (by omega),label]

theorem port_zero (I : Instance n) (H : Nat) (hc : c < 3)
    (label : SectionJ.Labels.labelAt (F0 (bridgeFace c)) l = v) (hv : v < 3) :
    nominalHeight CanB.footP (height I H) 1 CanB.e0 (bridgeFace c) l = 0 := by
  have hu : bridgeFace c < 561 := port_faces_upper c hc
  rw [literal_height I 0 0 H _ (by omega),label]
  exact flat_root _ _ _ _ hv

theorem port_speed (ready : Canonical reg mask) (hc : c < 3)
    (label : SectionJ.Labels.labelAt (F0 (bridgeFace c)) l = v)
    (one : v = c ∨ v = FanPath.start c) :
    s.localSpeed (bridgeFace c) l = atSide s c (FanPath.start c) v := by
  obtain ⟨x,hx,d⟩ := FanPath.patch_port (Sequence.flags I.problem) hc
  obtain ⟨a,b⟩ := endpoints d
  have hv : v < 3 := by have := (FanPath.ends hc).1; omega
  have hit : Column.corner x v := by rcases one with rfl|rfl <;> assumption
  have hz := (E0_port c hc).2
  obtain ⟨limit,touch,_⟩ := inc_spec _ hz
  have bit := (ready (portIdx c) hz).trans
    (decoded_port_bit 1 (by decide) CanB.e0 CanB.decode_e0 c hc)
  have swap : HullRows.side (RegisteredPatch.fixed (Sequence.flags I.problem) id)
      (E0 (portIdx c)) = HullRows.side id (E0 (portIdx c)) := by
    rw [(E0_port c hc).1]
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> rfl
  have ends : Column.corner x (E0 (portIdx c)).1 ∧ Column.corner x (E0 (portIdx c)).2 := by
    rw [(E0_port c hc).1]
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl
    · exact ⟨a,b⟩
    · exact ⟨a,b⟩
    · exact ⟨b,a⟩
  have side : HullRows.carries (HullRows.stamp id x)
      (HullRows.side (RegisteredPatch.fixed (Sequence.flags I.problem) id) (E0 (portIdx c))) := by
    rw [swap]
    exact HullRows.sorted reg.inj (RegisteredPatch.ordered _ hz) ends.1 ends.2
  have mem := (face_iff _ _).mp hx
  have meet := HullRows.pair reg.mesh (reg.labelled mem) (reg.external _ limit)
    (reg.separated mem limit) side (reg.carries_edge hz touch)
  have adj := edge_adj reg hz bit meet
  have name := order_label reg (bridgeFace c) limit l
  rw [label,fixed_small I.problem hv] at name
  have eq := (GuardHinge.agree reg.mesh (valid reg) s.glued.1 s.glued.2.2 adj
    ((read reg hx hit).trans name.symm)).2
  unfold atSide lookup lf
  rw [Chain.Patch.lookup_face _ _ _ _ hx _ _ d,recover s hx hit]
  exact eq.symm

theorem port_orthogonal (fine : Precision I.problem p q L) (ready : Canonical reg mask)
    (hc : c < 3) :
    dot (sub (fpPt (FanPath.start c)) (fpPt c))
      (sub (atSide s c (FanPath.start c) (FanPath.start c)) (atSide s c (FanPath.start c) c)) = 0 := by
  have hu : bridgeFace c < 561 := port_faces_upper c hc
  obtain ⟨a,b⟩ := root_labels hc
  have h := s.strain fine ready (bridgeFace c) (by omega) 0 2
  rw [port_label hc a,port_label hc b,port_speed s ready hc a (.inl rfl),
    port_speed s ready hc b (.inr rfl),port_zero I H hc a hc,port_zero I H hc b (FanPath.ends hc).1] at h
  grind only

end
end Bridge.Forward.Fan
