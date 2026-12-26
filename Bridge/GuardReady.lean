import Bridge.GuardBox

namespace Bridge.GuardReady
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open SectionI SectionI.TheoremT SectionI.Fib.CT SectionI.Fib.RT SectionC.DyadicBounds
open DeterministicTreeChecker (candidate)
open SingleCut GuardTree GuardErrors
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 15000

variable {n : Nat} {D : BinaryTarget.Data} {M : Mesh} {mask : List Bool}
  {p q H L C A k : Nat} {Q : Nat → RationalArea.Q3}

abbrev chart (I : Instance n) (p q H : Nat) :=
  Chain.Cuts.points I.problem p q (Chain.Cuts.fixedHeights (Padded.count I.problem) H I)

theorem length_bound {fs : List Bool} (reg : RegisteredPatch.Body D M fs id)
    (i : Nat) (hi : i < (BinaryTarget.points D).length) : i < HullLabels.vertices fs := by
  obtain ⟨hull,_,_,_⟩ := HullEdgeIncidence.meshFromData_decomposition D M reg.mesh
  obtain ⟨f,hf,mem⟩ := HullVertices.hullFacets_vertex_index_covered _ _ hull i hi
  have bounds := HullLabels.ordered fs _ (reg.labels.subset hf)
  omega

variable (I : Instance n) (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id)
  (fine : Chain.Precision I.problem p q L)
  (base : Chain.Cuts.unit_base D) (close : Close D (chart I p q H) Q C A k)

include reg in
theorem horizontal (p q H : Nat) (route : RouteValid M mask (traversal M mask)) :
    height D M mask (chart I p q H) 0 1 = height D M mask (chart I p q H) 0 0 := by
  obtain ⟨a,b⟩ := GuardRoot.labels reg route
  unfold height
  rw [a,b,chart,Chain.Cuts.points,Chain.Patch.positions,Chain.Patch.positions,
    ite_eq_left (by omega : 1 < 3+Padded.count I.problem),
    ite_eq_left (by omega : 0 < 3+Padded.count I.problem),Chain.Patch.left,Chain.Patch.right]
  rfl

include reg fine base close

theorem expansion (route : RouteValid M mask (traversal M mask)) (d : Nat)
    (enough : Enough M.faces.length C A k d) :
    ∃ r : Certificate D M mask (chart I p q H), r.d = d ∧
      r.X = candidate (trIn M mask) ∧
      r.U = Chain.Cuts.calculate M mask r.L (height D M mask (chart I p q H)) ∧
      r.t = t k ∧ r.a = GuardBudget.bits (precision M.faces.length C A) := by
  let z := Chain.Cuts.fixedHeights (Padded.count I.problem) H I
  have valid := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  obtain ⟨R,actual,ref,field,origin,root,nd,sign⟩ := Chain.Cuts.aligned reg route fine base z
  have zero : (R 0).a = (0,0) := by
    rw [origin,DeterministicTreeChecker.candidate_root]
    rfl
  have box (i : Nat) (hi : i < (BinaryTarget.points D).length) : RBox (chart I p q H i) :=
    GuardBox.all p q _ H I fine i (length_bound reg _ hi)
  have estimates := GuardLocal.estimates reg.mesh route close box ref nd actual zero sign enough
  have tiny : t k ≤ radius (GuardBudget.bits (precision M.faces.length C A) +
      GuardBudget.bits (precision M.faces.length C A) + d + 10) := by
    rw [t_eq]
    exact radius_mono _ _ enough
  exact ⟨GuardExpansion.certificate (records_valid M mask _ valid route) actual ref field nd
    origin.symm root.symm (horizontal I reg p q H route) estimates (t_pos k) d tiny,
    rfl,rfl,rfl,rfl,rfl⟩

theorem corners_match (enough : Enough M.faces.length C A k (Disk.digits (2*Padded.count I.problem)))
    (a : ExteriorRoute.Attach reg.join) :
    FixedReference.CornersMatch H I reg.join a := by
  have ref : GuardTransfer.Reference (Sequence.flags I.problem)
      (ExteriorFrame.frame reg.join).N H I (chart I p q H) := by
    rw [Sequence.frame_size I.problem _ rfl]
    exact Chain.Cuts.reference p q _ H I
  apply GuardTree.corners_match reg a H I ref
  intro mask _ route
  obtain ⟨r,e,_⟩ := expansion I reg fine base close route _ enough
  exact ⟨r,Nat.le_of_eq e.symm⟩

end
end Bridge.GuardReady
