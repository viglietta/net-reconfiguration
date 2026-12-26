import Bridge.EmitPlacement

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment CanonicalTreeUnfolding ConnectedDevelopment
open SectionI SectionI.Ext SectionI.TheoremT SectionI.Fib SectionI.Fib.FwdA
open SectionJ.Registered SectionJ.TheoremT SectionJ.TheoremT.SourcePhase SectionJ.Development
open SectionH.CountingExterior.ExteriorMesh SectionH.CountingExterior.ExteriorDecode
open SingleCut Chain.Cuts

noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 750000
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}

def height (I : Instance n) (H v : Nat) :=
  fixedHeights (Padded.count I.problem) H I (CanB.un1 v)

theorem literal_height (I : Instance n) (p q H : Nat)
    (i : Nat) (hi : i < 1797) (r : Fin 3) :
    nominalHeight CanB.footP (height I H) 1 CanB.e0 i r =
      (GuardReady.chart I p q H (fixed I.problem (SectionJ.Labels.labelAt (F0 i) r))).z := by
  change tableHeight _ _ _ _ i r = _
  rw [table_height_original _ _ _ _ i hi,X1H.extFaces_getD _ _ hi,labelAt_shift]
  let v := SectionJ.Labels.labelAt (F0 i) r
  have hv : v < 901 := by
    have ok := faceOK_at i hi
    change Ext.faceOK i (F0 i) = true at ok
    unfold Ext.faceOK at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    unfold v
    rcases fin3_cases r with rfl|rfl|rfl
    · exact ok.1.1.1
    · exact ok.1.1.2
    · exact ok.1.2
  have hu : CanB.un1 (sh 1 v) = v := by
    unfold CanB.un1 sh SectionC.FixedGuardConstruction.sourceShift
    split <;> (try split) <;> omega
  change height I H (sh 1 v) = _
  rw [height,hu]
  exact (Chain.Cuts.reference p q (Padded.count I.problem) H I v hv).2.symm

namespace Scene
variable (z : Scene I reg p q H C A k f mask)

theorem strain {L : Nat} (fine : Chain.Precision I.problem p q L)
    (ready : Canonical reg mask) :
    FieldStrain 1797 ideal (nominalHeight CanB.footP (height I H) 1 CanB.e0) 0 z.localSpeed := by
  intro i hi x y
  have m := ExteriorRoute.face_bound reg.join reg.attachment i hi
  have high (r : Fin 3) :
      nominalHeight CanB.footP (height I H) 1 CanB.e0 i r =
        (GuardReady.chart I p q H (GuardOrder.label D (reg.join.face i)
          ((order reg i).index r))).z := by
    rw [order_label _ _ hi,literal_height I p q H i hi r]
  rw [← z.placement fine ready i hi,high,high,← GuardTree.name reg.mesh z.route _ m,
    ← GuardTree.name reg.mesh z.route _ m]
  simp only [localRef,localSpeed,reference,originalLayout,speed,GuardTree.restore,corner_permute]
  exact z.frame.field.2 _ (GuardTree.limit z.route _ m) _ _

end Scene
end
end Bridge.Forward
