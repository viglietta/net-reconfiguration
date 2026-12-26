import Bridge.LeafRow

namespace Bridge.Forward.Mixed
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open RationalTreeDevelopment SectionI SectionI.Fib SectionI.Ext SectionI.TheoremT SectionI.PropW
open SectionC.DyadicBounds SectionC.SourcePlacement SectionK.ExteriorGrid SectionK.MixedFaces
open SectionH.CountingExterior.ExteriorMesh SectionJ.Registered SectionJ.TheoremT.SourcePhase
open SingleCut Chain.Cuts
noncomputable section
open SectionJ.Canonical SectionJ.Canonical.X1F
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000
variable {n : Nat} {I : Instance n} {D : BinaryTarget.Data} {M : Mesh}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)
def leafAt (c : Nat) : Fin 3 := if c = 0 then 1 else 0
def portAt (c : Nat) : Fin 3 := if c = 0 then 0 else 2

theorem leaf_spec {c j : Nat} (h : Leaf c j) :
    c < 2 ∧ j < 561 ∧ extName j (leafAt c) = c ∧ extName 140 (portAt c) = c ∧
    outerStrict (ray c) c j (leafAt c) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,?_⟩ <;>
    intro r <;> rcases fin3_cases r with rfl|rfl|rfl <;> decide +kernel

theorem leaf_margin {c j : Nat} (h : Leaf c j) {d : Rat} (m : Margins z.localSpeed d) :
    2*d ≤ det (ray c) (sub (z.localSpeed 140 (portAt c)) (z.localSpeed j (leafAt c))) := by
  have hc := (leaf_spec h).1
  obtain ⟨inC,nz,inR⟩ := leaf_ok hc
  have b := m _ inC nz _ inR true (leaf_sign hc)
  have a : (contact c).2.1 = j ∧ (contact c).1 = 140 ∧
      (contactRow (contact c) (pickRow c)).1 = (leafAt c).val ∧
      (contactRow (contact c) (pickRow c)).2.1 = (portAt c).val := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have mod3 (i : Fin 3) : slot i.val = i := by
    rcases fin3_cases i with rfl|rfl|rfl <;> rfl
  rw [value,a.1,a.2.1,a.2.2.1,a.2.2.2,mod3,mod3] at b
  simp only [rowSign,ray,smul,det,det2,sub,sub2] at b ⊢
  grind only

theorem leaf_anchor {c : Nat} (ready : Canonical reg mask) (hc : c < 2)
    (lab : extName 140 (portAt c) = c) :
    X z (floorFace I) c = Y z 140 (portAt c) := by
  apply Attach.exact z
  have same := (floor_corner reg (show c=0 ∨ c=1 by omega)).trans
    (ext_name reg (by decide : 140 < 1797) (by omega : c < 3) (portAt c) lab).symm
  exact identify reg (floor_joint ready) same

end
end Bridge.Forward.Mixed
