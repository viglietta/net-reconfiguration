import Bridge.CapSides
import Bridge.PatchInternal

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
open CanonicalTreeUnfolding ConnectedDevelopment SectionI.Strong MeshGlue
open SectionH.CountingExterior.ExteriorDecode ColumnFaces
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)
abbrev floorFace (I : Instance n) := cap (Sequence.flags I.problem) 4

theorem floor_list (I : Instance n) : listed I (floorFace I) :=
  cap_list _ (.inr (.inr rfl))

theorem floor_joint (ready : Canonical reg mask) :
    Adjacent M mask (faceNo D (floorFace I)) (reg.join.face 140) := by
  have g := anchor_adj ready (a:=4) (.inr (.inr rfl))
  rw [show bridgeFace (portFor 4) = 140 by decide +kernel] at g
  exact g

theorem identify {i j : Nat} {a b : Fin 3} (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (adj : Adjacent M mask i j) (eq : GuardOrder.label D i a = GuardOrder.label D j b) :
    MeshIdentified M mask (i,a.val) (j,b.val) := by
  obtain ⟨k,hk,bit,meet⟩ := adj
  rcases meet with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases GuardHinge.endpoint reg.mesh (Fan.valid reg) hk eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .left k hk bit
    · exact .right k hk bit
  · rcases GuardHinge.endpoint reg.mesh (Fan.valid reg) hk eq.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .symm (.left k hk bit)
    · exact .symm (.right k hk bit)

theorem ext_name {j v : Nat} (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (hj : j < 1797) (hv : v < 3) (r : Fin 3) (eq : SectionJ.Labels.labelAt (F0 j) r = v) :
    GuardOrder.label D (reg.join.face j) ((order reg j).index r) = v := by
  rw [order_label _ _ hj,eq,fixed_small _ hv]

theorem floor_corner {v : Nat} (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (h : v = 0 ∨ v = 1) :
    GuardOrder.label D (faceNo D (floorFace I)) (Fan.home D (faceNo D (floorFace I)) v) = v :=
  Fan.read reg (floor_list I) (by rcases h with rfl|rfl <;> simp [floorFace,cap,Bridge.Column.corner])

theorem joined {j : Nat} (ready : Canonical reg mask) (near : j = 1 ∨ j = 140 ∨ j = 145)
    (split : Split reg mask (floorFace I) j) : False := by
  have link := floor_joint ready
  have hj : j < 1797 := by omega
  have use_corner (v : Nat) (h : v = 0 ∨ v = 1) (r : Fin 3)
      (mid : SectionJ.Labels.labelAt (F0 140) r = v)
      (endp : SectionJ.Labels.labelAt (F0 j) 0 = v)
      (adj : Adjacent M mask (reg.join.face 140) (reg.join.face j)) : False := by
    have capLabel := floor_corner reg h
    have port := ext_name reg (by decide : 140 < 1797) (by omega) r mid
    have fixed := ext_name reg hj (by omega) 0 endp
    have one := identify reg link (capLabel.trans port.symm)
    have two := identify reg adj (port.trans fixed.symm)
    have k := (GluedPart.meshGlueB_iff M mask (Fan.valid reg) _ _ _
      (Fan.bound reg (floor_list I)) (ExteriorRoute.face_bound reg.join reg.attachment j hj)
      (Fan.home D (faceNo D (floorFace I)) v).isLt).mpr
        ⟨_,((order reg j).index 0).isLt,one.trans two⟩
    exact Bool.noConfusion (k.symm.trans (split.2 _))
  rcases near with rfl|rfl|rfl
  · apply use_corner 0 (.inl rfl) 0 (by decide +kernel) (by decide +kernel)
    have l := edge_adj reg (by decide : 3 < 2697)
      ((ready 3 (by decide)).trans (by decide +kernel))
      (ExteriorRoute.link reg.join 3 (by decide) (by decide +kernel))
    rw [show I0 3 = (1,140) by decide +kernel] at l
    obtain ⟨i,b,k,e⟩ := l
    exact ⟨i,b,k,e.symm.imp And.symm And.symm⟩
  · obtain ⟨i,b,k,e⟩ := link
    exact split.1 ⟨i,b,k,e.imp id And.symm⟩
  · apply use_corner 1 (.inr rfl) 2 (by decide +kernel) (by decide +kernel)
    have l := edge_adj reg (by decide : 14 < 2697)
      ((ready 14 (by decide)).trans (by decide +kernel))
      (ExteriorRoute.link reg.join 14 (by decide) (by decide +kernel))
    rw [show I0 14 = (140,145) by decide +kernel] at l
    exact l

end
end Bridge.Forward.Mixed
