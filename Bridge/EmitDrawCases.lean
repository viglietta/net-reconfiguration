import Bridge.EmitDrawFrame
import Bridge.Drawing

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter SectionI.Strong PairClasses SingleCut
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 450000

theorem reverse {M : Mesh} {mask : List Bool} {i j : Nat}
    (u : Unglued M mask i j) : Unglued M mask j i := by
  refine ⟨?_,?_⟩
  · rintro ⟨e,he,b,p⟩
    exact u.1 ⟨e,he,b,Or.symm p⟩
  · intro c
    cases h : MeshGlue.meshGlueB M mask j i c.val with
    | false => rfl
    | true =>
      simp only [MeshGlue.meshGlueB,List.any_eq_true,List.mem_range,beq_iff_eq] at h
      obtain ⟨d,hd,eq⟩ := h
      have rev : MeshGlue.meshGlueB M mask i j d = true := by
        simp only [MeshGlue.meshGlueB,List.any_eq_true,List.mem_range,beq_iff_eq]
        exact ⟨c.val,c.isLt,eq.symm⟩
      exact rev.symm.trans (u.2 ⟨d,hd⟩)

namespace Scene
variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {I : Instance n}
    {reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id}
    {p q H C A k f : Nat} {mask : List Bool}
    (z : Scene I reg p q H C A k f mask)

def Patch : Prop :=
  ∀ i ∈ reg.join.patch.faces, ∀ j ∈ reg.join.patch.faces, i ≠ j →
    Unglued M mask i j → Drawing.Apart (z.actual i) (z.actual j)

def Mixed : Prop :=
  ∀ i ∈ reg.join.patch.faces, ∀ j, j < 1797 → i ≠ reg.join.face j →
    Unglued M mask i (reg.join.face j) →
    Drawing.Apart (z.actual i) (z.actual (reg.join.face j))

def Exterior : Prop :=
  ∀ i j, i < 1797 → j < 1797 → reg.join.face i ≠ reg.join.face j →
    Unglued M mask (reg.join.face i) (reg.join.face j) →
    Drawing.Apart (z.actual (reg.join.face i)) (z.actual (reg.join.face j))

theorem axes (patch : z.Patch) (mixed : z.Mixed) (ext : z.Exterior) :
    Drawing.Axes M mask z.X := by
  intro i j hi hj ne u
  rcases reg.attachment.cover i hi with inside|⟨i',hi',rfl⟩ <;>
    rcases reg.attachment.cover j hj with other|⟨j',hj',rfl⟩
  · exact patch _ inside _ other ne u
  · exact mixed _ inside _ hj' ne u
  · exact (mixed _ other _ hi' ne.symm (reverse u)).symm
  · exact ext _ _ hi' hj' ne u

end Scene
end
end Bridge.Forward
