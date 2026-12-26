import Bridge.FixedBody
import Bridge.RegisteredJoin
import Bridge.ChainRoots

namespace Bridge.Assembled
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.Strong.StrictCert
open ConvexUnfolding.SectionI.Strong.MeshGlue ConvexUnfolding.SectionI.PropW
open SingleCut

open Opening RowsFromFrame ExteriorFrame RowConnectivity
noncomputable section

def Drawing (M : Mesh) (h : List Bool) : Prop :=
  ∃ q : Nat → Triangle Rat, MaskGlued M h q ∧
    (∀ i, i < M.faces.length → Develops (q i) (faceAt M i).triangle) ∧
    (∀ i j, i < M.faces.length → j < M.faces.length → i ≠ j →
      PairTest (q i) (q j) (fun k => meshGlueB M h i j k.val))

variable {n : Nat} (I : Instance n) (bits : Complexity.Word)
  {M : Mesh} (p : Join M (Sequence.flags I.problem)) (outside : Fin M.edges.length → Bool)

abbrev generated := generate (frame p) outside I rfl

abbrev number := Installed.chart I bits (generated I p outside) (frame p) rfl
  (atEdges (frame p) outside I rfl)

def inRange (a : SingleCut.Column.Seats (Sum (Fin n) Bool))
    (j : SingleCut.Column.Switches (Slots.Item I.problem.cnf)) :=
  let load := RowOwnership.physicalWeight (frame p) outside I rfl a j
  Padded.T I.problem - Padded.h I.problem ≤ load ∧ load ≤ Padded.T I.problem + Padded.h I.problem

open ExteriorRoute

structure Geometry (a : Attach p) where
  reliefIndex : Nat
  disks : FixedReference.CornersMatch reliefIndex I p a
  precision : Nat
  scale : Nat
  accuracy : Nat
  roots : ChainRoots.Data I.problem (Installed.table I (generated I p (ExteriorRoute.outside p)))
    (valid .weak bits) (number I bits p (ExteriorRoute.outside p)) precision scale accuracy
  draw : ∀ a j, inRange I p (ExteriorRoute.outside p) a j →
    Drawing M (word (frame p) (ExteriorRoute.outside p) I rfl a j)

structure Data where
  raw : BinaryTarget.Data
  read : BinaryTarget.parse bits = some raw
  mesh : Mesh
  body : RegisteredPatch.Body raw mesh (Sequence.flags I.problem) id
  geometry : Geometry I bits body.join body.attachment

variable (data : Data I bits)

theorem parsed : BinaryTarget.parseMesh bits = some data.mesh := by
  unfold BinaryTarget.parseMesh
  rw [data.read]
  exact data.body.mesh

abbrev rows := generated I data.body.join (ExteriorRoute.outside data.body.join)

def install : Installed.MeshData I bits (rows I bits data) where
  mesh := data.mesh
  frame := frame data.body.join
  parsed := parsed I bits data
  shape := rfl
  edges := atEdges (frame data.body.join) (ExteriorRoute.outside data.body.join) I rfl
  ν := ConvexUnfolding.SectionC.DyadicBounds.radius 600
  disks := DiskPhysical.disks data.body.join _ I
    (FixedReference.angles _ _ _ _ data.geometry.disks)
  roots := data.geometry.roots.bind
  layouts := by
    intro a j fit
    have mesh := BinaryTarget.parseMesh_valid _ _ (parsed I bits data)
    exact ⟨ExteriorRoute.route data.body.join data.body.attachment mesh I rfl a j,
      data.geometry.draw a j ((RowOwnership.physical_load_iff (frame data.body.join)
        (ExteriorRoute.outside data.body.join) I rfl a j).mpr fit)⟩

end
end Bridge.Assembled
