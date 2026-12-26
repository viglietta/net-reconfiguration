import Bridge.EmitPorts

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

abbrev atlas := layoutOf CanB.footP 1 CanB.e0
abbrev joints := selectedHinges 1 CanB.e0 atlas
abbrev mark (i : Nat) (a : Fin 3) := SectionJ.Labels.labelAt (lface atlas i) a

variable {i j : Nat} {a b c d : Fin 3}

theorem coincident (hi : i < 1797) (hj : j < 1797)
    (eq : mark i a = mark j c) :
    GuardOrder.label D (reg.join.face i) ((order reg i).index a) =
      GuardOrder.label D (reg.join.face j) ((order reg j).index c) := by
  have orig := congrArg (lorig 1 atlas) eq
  unfold mark atlas at orig
  rw [table_corner_origin _ _ _ _ hi a,table_corner_origin _ _ _ _ hj c,
    X1H.extFaces_getD _ _ hi,X1H.extFaces_getD _ _ hj,labelAt_shift,labelAt_shift] at orig
  rw [order_label _ _ hi,order_label _ _ hj]
  exact congrArg _ (sh_eq.mp orig)

theorem next_external (ready : Canonical reg mask)
    {e : Nat × Nat × (Nat × Nat)} (he : e ∈ joints) :
    Adjacent M mask (reg.join.face e.1) (reg.join.face e.2.1) := by
  obtain ⟨x,hx,kept,np,rfl⟩ := mem_selectedHinges _ _ _ _ he
  exact edge_adj reg hx ((ready x hx).trans kept) (ExteriorRoute.link reg.join x hx np)

namespace Scene

variable (z : Scene I reg p q H C A k f mask)

theorem glued :
    MaskGlued M mask z.reference ∧ MaskOpposite M mask z.reference ∧
    FieldGluedMask M mask z.speed := by
  have valid := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  obtain ⟨same,opp⟩ := original_tree_geometry M mask _ valid z.route z.Lay
    z.frame.reference.1 z.frame.reference.2.2
  exact ⟨same,opp,GuardTree.pull_glue z.route
    (fun i hi hi' => (z.frame.reference.1 i hi hi').1) z.frame.field.1⟩

theorem agree (hi : i < 1797) (hj : j < 1797)
    (adj : Adjacent M mask (reg.join.face i) (reg.join.face j))
    (eq : mark i a = mark j c) :
    corner (z.localRef i) a = corner (z.localRef j) c ∧ z.localSpeed i a = z.localSpeed j c := by
  have valid := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  rw [localRef,localRef,corner_permute,corner_permute]
  exact GuardHinge.agree reg.mesh valid z.glued.1 z.glued.2.2 adj (coincident hi hj eq)

theorem opposite (hi : i < 1797) (hj : j < 1797)
    (adj : Adjacent M mask (reg.join.face i) (reg.join.face j))
    (ab : a ≠ b) (cd : c ≠ d) (ac : mark i a = mark j c) (bd : mark i b = mark j d) :
    Opposite (corner (z.localRef j) c) (corner (z.localRef j) d)
      (corner (z.localRef i) (remaining a b)) (corner (z.localRef j) (remaining c d)) := by
  have valid := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  simp only [localRef,corner_permute,index_remaining _ _ _ ab,index_remaining _ _ _ cd]
  exact GuardHinge.opposite reg.mesh valid z.glued.1 z.glued.2.2 z.glued.2.1 adj
    (order_ne _ ab) (order_ne _ cd) (coincident hi hj ac) (coincident hi hj bd)

theorem coherent (ready : Canonical reg mask) :
    SelectedCornerGlued CanB.footP 1 CanB.e0 z.localSpeed := by
  intro e he a c eq _
  simp only [← labelAt_HGTcorner] at eq
  obtain ⟨hi,hj⟩ := selectedHinges_faces 1 CanB.e0 atlas e he
  exact (z.agree (a:=a) (c:=c) hi hj (next_external ready he) eq).2.symm

end Scene
end
end Bridge.Forward
