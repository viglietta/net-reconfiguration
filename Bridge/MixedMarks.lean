import Bridge.MixedTravel
import ConvexUnfolding.Nets.Strong.LemmaP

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

theorem retain {i j : Nat} {r s : Fin 3} (mesh : BinaryTarget.meshFromData D = some M)
    (adj : Adjacent M mask i j) (eq : GuardOrder.label D i r = GuardOrder.label D j s) :
    MeshIdentified M mask (i,r.val) (j,s.val) := by
  have valid := (HullEdgeIncidence.meshFromData_decomposition D M mesh).2.2.2
  obtain ⟨e,he,bit,ends⟩ := adj
  rcases ends with ⟨a,b⟩|⟨a,b⟩
  · rw [← a,← b] at eq ⊢
    rcases GuardHinge.endpoint mesh valid he eq with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y]; exact .left e he bit
    · rw [x,y]; exact .right e he bit
  · rw [← a,← b] at eq ⊢
    rcases GuardHinge.endpoint mesh valid he eq.symm with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y]; exact .symm (.left e he bit)
    · rw [x,y]; exact .symm (.right e he bit)

abbrev extName (j : Nat) := SectionJ.Labels.labelAt (F0 j)

def Attach (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
    (mask : List Bool) (u : Face) (c j : Nat) (r : Fin 3) :=
  MeshIdentified M mask (faceNo D u,(home D (faceNo D u) c).val)
    (reg.join.face j,((order reg j).index r).val)

variable {u w : Face} {c j a : Nat} {r s : Fin 3}

theorem Attach.exact (h : Attach reg mask u c j r) :
    X z u c = Y z j r := by
  have hu := SectionJ.AssemblyView.original_mask_unfolding M mask (Fan.valid reg) z.route z.X z.frame.actual
  have eq := SectionJ.VertexRays.identified_developed M mask z.actual hu.1 h
  rw [X,Y,Scene.localActual,corner_permute]
  simpa only [fin3_val] using eq

theorem Attach.push (h : Attach reg mask u c j r) (same : Same D M mask c w u) :
    Attach reg mask w c j r := MeshIdentified.trans same h

theorem Attach.clash (h : Attach reg mask u c j r) (hu : listed I u) (hj : j < 1797)
    (un : Split reg mask u j) : False := by
  have eq := (GluedPart.meshGlueB_iff M mask (Fan.valid reg) _ _ _
    (Fan.bound reg hu) (ExteriorRoute.face_bound reg.join reg.attachment j hj)
    (home D (faceNo D u) c).isLt).mpr ⟨_,((order reg j).index r).isLt,h⟩
  exact Bool.noConfusion (eq.symm.trans (un.2 _))

theorem at_port (ready : Canonical reg mask) (ha : a=0 ∨ a=1 ∨ a=4)
    (hc : c < 3) (m : onFace (cap (Sequence.flags I.problem) a) c)
    (eq : extName (bridgeFace (portFor a)) r = c) :
    Attach reg mask (cap (Sequence.flags I.problem) a) c (bridgeFace (portFor a)) r := by
  have b : bridgeFace (portFor a) < 1797 := by
    rcases ha with rfl|rfl|rfl <;> decide +kernel
  have lab := order_label reg _ b r
  rw [show SectionJ.Labels.labelAt (F0 _) r = c from eq,fixed_small I.problem hc] at lab
  exact retain reg.mesh (anchor_adj ready ha) ((read reg (cap_list _ ha) m).trans lab.symm)

theorem Attach.next {l : Nat} (h : Attach reg mask u c j r)
    (hj : j < 1797) (hl : l < 1797)
    (edge : Adjacent M mask (reg.join.face j) (reg.join.face l))
    (eq : extName j r = extName l s) :
    Attach reg mask u c l s := by
  apply MeshIdentified.trans h
  apply retain reg.mesh edge
  rw [order_label _ _ hj,order_label _ _ hl]
  exact congrArg _ eq

theorem identified {i j : Nat} (valid : MeshValid M)
    (hi : i < M.faces.length) (hj : j < M.faces.length)
    (h : ¬ PairClasses.Unglued M mask i j) :
    ∃ r s : Fin 3, MeshIdentified M mask (i,r.val) (j,s.val) := by
  by_cases e : PairClasses.Hinge M mask i j
  · obtain ⟨a,ha,bit,hits⟩ := e
    rcases hits with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,_,.left a ha bit⟩
    · exact ⟨_,_,.symm (.left a ha bit)⟩
  by_cases b : ∀ r : Fin 3, meshGlueB M mask i j r.val = false
  · exact False.elim (h ⟨e,b⟩)
  obtain ⟨r,hr⟩ := Classical.not_forall.mp b
  obtain ⟨s,hs,m⟩ := (GluedPart.meshGlueB_iff M mask valid i j r.val hi hj r.isLt).mp
    (by cases h : meshGlueB M mask i j r.val with
    | true => rfl
    | false => contradiction)
  exact ⟨r,⟨s,hs⟩,m⟩

include reg in
theorem attached (hu : listed I u) (hj : j < 1797) (h : ¬ Split reg mask u j) :
    ∃ r, let v := extName j r
         v < 3 ∧ onFace u v ∧ Attach reg mask u v j r := by
  have hi := Fan.bound reg hu
  have ho := ExteriorRoute.face_bound reg.join reg.attachment j hj
  obtain ⟨s,t,idn⟩ := identified (Fan.valid reg) hi ho h
  let r := (order reg j).inverse.index t
  have eq : (order reg j).index r = t := inverse_index _ _
  have hit := LemmaP.meshIdentified_point M mask (Fan.valid reg) _ _ idn
  simp only [LemmaP.pointOf,fin3_val] at hit
  have lab : GuardOrder.label D (faceNo D u) s = GuardOrder.label D (reg.join.face j) t :=
    BodyFacets.label_of_corner D M reg.mesh _ _ hi ho _ _ hit
  rw [← eq,order_label _ _ hj] at lab
  have m := label_member (reg:=reg) hu s
  rw [lab] at m
  have lim := (Patch.coherent _).below _ ((ColumnFaces.face_iff _ _).mp hu) _ m
  rw [Bridge.Column.size,fixed_value] at lim
  have short : extName j r < 3 := by
    have := Sequence.flags_count I.problem
    unfold extName
    split at lim <;> omega
  rw [fixed_small I.problem short] at m lab
  refine ⟨r,short,m,?_⟩
  rw [Attach,home_read reg.mesh hi lab,eq]
  exact idn

end
end Bridge.Forward.Mixed
