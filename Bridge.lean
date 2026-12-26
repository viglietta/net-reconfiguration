import Bridge.Attachment
import Bridge.Search
import Bridge.Binary
import Bridge.TableGuard
import Bridge.RootSources
import Bridge.Opening
import Bridge.ExtraAngle
import Bridge.BitSize
import Bridge.Execution
import Bridge.NCLGraph
import Bridge.Installed
import Bridge.PassSearch
import Bridge.GateAdvance
import Bridge.Assembled
import Bridge.EmitInfo
import Bridge.Bodies
import Bridge.UpperFaces
import Bridge.ChainCuts
import Bridge.EmitLoad
import Bridge.PointCompiler
import Bridge.ReferenceUpper
import Bridge.EmitBits
import Bridge.ChainReference
import Bridge.GuardRatio
import Bridge.ReferenceShell
import Bridge.ChainReady
import Bridge.EmitPhysical
import Bridge.EmitFixed
import Bridge.CertifiedSolid
import Bridge.CertifiedReverse
import Bridge.ClearancePlan
import Bridge.FirstWindow
import Bridge.HeightRemainder
import Bridge.ReductionMap
import Bridge.FullClearance
import Bridge.FinalDrawing
import Bridge.SourceHardness
import Complexity.Reductions

namespace Bridge
open SingleCut

variable {n m : Nat} {V : Type} (I : Instance n)
    (b : Body I.problem V m) (bits : Complexity.Word)

def Opens : Prop :=
  ∀ a j, SingleCut.Column.Fits I.problem.hardware a j →
    Net Rat .strict bits (Spokes.place b.layout a j)

theorem reduction {T h : Nat}
    (design : b.Design)
    (inverse : Inverse.Evidence b bits T h)
    (forward : Opens I b bits) :
    Net Rat .strict bits (b.endpoint I.initial) ∧
    Net Rat .strict bits (b.endpoint I.final) ∧
    ∀ rule, connected rule bits (b.endpoint I.initial) (b.endpoint I.final) = true ↔
      I.canReverse := by
  refine ⟨forward _ _ (I.problem.fits I.legalInitial),
    forward _ _ (I.problem.fits I.legalFinal), ?_⟩
  intro rule
  let actual : Body I.problem V m := { b with valid := valid rule bits }
  have g1 : actual.G1 := Inverse.discharge rule inverse
  have g2 : actual.G2 := fun a j ok => (conditions Rat rule).2 (forward a j ok)
  have hd : actual.Design := by
    exact ⟨design.distinct, design.large, design.wp, design.wq, design.wo, design.wy,
      design.pinned, design.extra, design.neighbors, design.spoke, design.baseline⟩
  exact I.decision actual hd g1 g2

theorem from_obstructions {M : ConvexUnfolding.MaskAdapter.Mesh} {F : Frame M} {T h : Nat}
    (design : b.Design) (numbering : Numbering b F)
    (parsed : ConvexUnfolding.BinaryTarget.parseMesh bits = some M)
    (guards : Obstruction.Rejects F) (roots : RootTests b F T h)
    (total : (b.all.map b.w).sum = 3*T) (cap : b.cap = T+h) (width : b.span = 2*h)
    (forward : Opens I b bits) :
    Net Rat .strict bits (b.endpoint I.initial) ∧
    Net Rat .strict bits (b.endpoint I.final) ∧
    ∀ rule, connected rule bits (b.endpoint I.initial) (b.endpoint I.final) = true ↔
      I.canReverse :=
  reduction I b bits design
    (inverse_of_obstructions numbering parsed guards roots total cap width) forward

structure Realization where
  mesh : ConvexUnfolding.MaskAdapter.Mesh
  frame : Frame mesh
  parsed : ConvexUnfolding.BinaryTarget.parseMesh bits = some mesh
  design : b.Design
  numbers : Numbering b frame
  P : Nat
  h : Nat
  digits : Nat
  ν : Rat
  range : h ≤ b.scale * I.problem.U
  width : b.span = 2*h
  offset : b.offset = LoadScale.first P (b.scale * I.problem.U - h) h
  account : (b.all.map b.w).sum =
    LoadScale.first P (b.scale * I.problem.U - h) h + P +
      LoadScale.last P (b.scale * I.problem.U - h) h
  disks : Disk.TableData frame (LoadScale.T P (b.scale * I.problem.U - h) h) digits
  roots : RootSources.Data numbers (LoadScale.T P (b.scale * I.problem.U - h) h) h ν
  layouts : ∀ a j, SingleCut.Column.Fits I.problem.hardware a j →
    Opening.Layout mesh (hinges (Spokes.place b.layout a j))

theorem from_coordinates (g : Realization I b bits) :
    Net Rat .strict bits (b.endpoint I.initial) ∧
    Net Rat .strict bits (b.endpoint I.final) ∧
    ∀ rule, Binary.language rule
      (Binary.instanceWord bits (b.endpoint I.initial) (b.endpoint I.final)) ↔ I.canReverse := by
  have mesh := ConvexUnfolding.BinaryTarget.parseMesh_valid _ _ g.parsed
  have opens : Opens I b bits := fun a j fit => Opening.strict g.parsed (g.layouts a j fit)
  have sum := g.account.trans (LoadScale.ends _ _ _).2.2
  have cap : b.cap = LoadScale.T g.P (b.scale * I.problem.U - g.h) g.h + g.h := by
    rw [Body.cap,g.offset]
    exact LoadScale.offset _ _ _ _ g.range
  obtain ⟨first,last,iff⟩ := from_obstructions I b bits g.design g.numbers g.parsed
    (Disk.table_rejection g.disks) (RootBudget.tests mesh (RootSources.bind g.roots))
    sum cap g.width opens
  obtain ⟨M,p,size,_⟩ := first
  exact ⟨opens _ _ (I.problem.fits I.legalInitial),last,fun r =>
    (Binary.on_mesh r p size _ _).trans (iff r)⟩

open Complexity

def Hard (L : Language) : Prop := ∀ A, TapeSpace.InPSPACE A → PolyRed A L
def Complete (L : Language) : Prop := TapeSpace.InPSPACE L ∧ Hard L

theorem membership (r : Rule) : TapeSpace.InPSPACE (Binary.language r) :=
  PassSearch.membership (GateAdvance.go_poly r) (GateAdvance.go_pair r)

namespace Installed
variable (rows : Rows I m)

noncomputable def realize (data : MeshData I bits rows) :
    Realization I (model I bits rows) bits where
  mesh := data.mesh
  frame := data.frame
  parsed := data.parsed
  design := Padded.design I.problem (table I rows) _
  numbers := chart I bits rows data.frame data.shape data.edges
  P := Padded.M I.problem
  h := Padded.h I.problem
  digits := 2 * Padded.count I.problem
  ν := data.ν
  range := (Padded.range I.problem (two I)).1
  width := Padded.width I.problem
  offset := rfl
  account := Padded.account I.problem (table I rows) _
  disks := guard_data I data.disks
  roots := data.roots
  layouts := data.layouts

end Installed
end Bridge
