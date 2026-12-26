import Bridge.Binary
import Bridge.Padded
import Bridge.RowOrder
import Bridge.SequenceNumbers
import Bridge.TableGuard
import Bridge.RootSources
import Bridge.Opening

namespace Bridge.Installed
open SingleCut ConvexUnfolding MaskAdapter
open ConvexUnfolding.SectionC.DyadicBounds
variable {n m : Nat} (I : Instance n) (bits : Complexity.Word)

theorem two : 2 ≤ I.problem.labels.length := by
  change 2 ≤ (((Sum.inr false : Sum (Fin n) Bool) :: Sum.inr true ::
    (List.finRange n).map Sum.inl).flatMap Digits.labels).length
  simp [Digits.labels]

theorem precision : (Padded.T I.problem : Rat) ≤ power (2 * Padded.count I.problem) := by
  have lt := Padded.target I.problem (two I)
  have bound : Padded.T I.problem ≤ 2 ^ (2 * Padded.count I.problem) := by
    rw [Nat.pow_mul]
    exact Nat.le_of_lt lt
  unfold power
  exact_mod_cast bound

abbrev Edge := Plan.Row (Sum (Fin n) Bool) (Slots.Item I.problem.cnf) (Padded.s I.problem)

structure Rows (m : Nat) where
  row : Fin m → Edge I
  start : Plan.Row.start ∈ List.ofFn row
  once : ∀ z b, (List.ofFn row).countP (fun r => r.hit z b) = 1

variable (rows : Rows I m)
noncomputable def table := Plan.Table.ofRows rows.row rows.start rows.once

noncomputable def model := Padded.body I.problem (table I rows) (valid .weak bits)

noncomputable def pair :=
  let b := model I bits rows
  Binary.instanceWord bits (b.endpoint I.initial) (b.endpoint I.final)

open ConvexUnfolding.MaskPermutation
open Disk in
def LocalDisks {M : Mesh} (F : Frame M) : Prop :=
  ∀ b ∈ F.guards, ∃ (c : Obstruction.Copy M b) (t : Table F.N (Padded.T I.problem)),
    (∀ i ∈ b.faces, i < M.faces.length) ∧
    ∀ h, MeshValid M → RouteValid M h (traversal M h) → b.Joined M h →
      ∃ (k : Corners M h) (ord : Nat → Order),
        LinearData t.model c h (ordered c ord k.L) (orderedV c ord k.U) ∧
        digits (2*Padded.count I.problem) ≤ k.d

theorem guard_data {M : Mesh} {F : Frame M} (localFacts : LocalDisks I F) :
    Disk.TableData F (Padded.T I.problem) (2 * Padded.count I.problem) :=
  ⟨precision I,localFacts⟩

noncomputable def chart {M : Mesh} (F : Frame M) (shape : F.flags = Sequence.flags I.problem)
    (edges : Sequence.AtEdges I.problem (table I rows) F) :
    Numbering (model I bits rows) F :=
  Sequence.numbering I.problem (table I rows) F (valid .weak bits)
    (Sequence.frame_size I.problem F shape) (Sequence.agree _ _ _ edges)

structure MeshData where
  mesh : Mesh
  frame : Frame mesh
  parsed : BinaryTarget.parseMesh bits = some mesh
  shape : frame.flags = Sequence.flags I.problem
  edges : Sequence.AtEdges I.problem (table I rows) frame
  ν : Rat
  disks : LocalDisks I frame
  roots : RootSources.Data (chart I bits rows frame shape edges)
    (Padded.T I.problem) (Padded.h I.problem) ν
  layouts : ∀ a j, SingleCut.Column.Fits I.problem.hardware a j →
    Opening.Layout mesh (hinges (Spokes.place (table I rows).layout a j))

end Bridge.Installed
