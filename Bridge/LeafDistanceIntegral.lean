import Bridge.LeafDistance
import Bridge.IntegralReduction

namespace Bridge.Leaf
open SingleCut Complexity ConvexUnfolding
open Emit.Fixed (word standard drawing)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 200000

variable {bits new : Word} {raw scaled : BinaryTarget.Data} {m : Nat} {a z : Masks.Mask m}

theorem allowed_eq (same : BinaryTarget.faceLabels raw = BinaryTarget.faceLabels scaled) :
    @Pivot.allowed m raw = @Pivot.allowed m scaled := by
  unfold Pivot.allowed Pivot.small Pivot.actual
  rw [same]

theorem Exact.transfer {budget : Nat → Prop} (e : Exact bits raw a z budget)
    (t : Integral.Transfer bits new) (parsed : BinaryTarget.parse new = some scaled) :
    Exact new scaled a z budget := by
  have labels := t.labels _ _ e.parsed parsed
  refine ⟨parsed,(t.net _ _).mp e.start,(t.net _ _).mp e.finish,?_,?_⟩
  · unfold Weak
    rw [← t.eq m .weak]
    exact e.weak
  · unfold StrictLeaf
    rw [← t.eq m .strict, ← allowed_eq labels]
    exact e.leaf

variable {n : Nat} (I : Instance n) (data : Assembled.Data I bits)

theorem canonical_integer (t : Integral.Transfer bits new)
    (parsed : BinaryTarget.parse new = some scaled)
    {x y : Sum (Fin n) Bool → Bool} (hx : Marked.models I.problem.cnf x)
    (hy : Marked.models I.problem.cnf y) :
    Exact new scaled (endpoint I data x) (endpoint I data y) (Budget I.problem x y) :=
  (canonical I data hx hy).transfer t parsed

def Printed (w : Word) (budget : Nat → Prop) : Prop :=
  ∃ (k : Nat) (mesh : Word) (D : BinaryTarget.Data) (a z : Masks.Mask k),
    w = Binary.instanceWord mesh a z ∧ Integral.IntegerMesh mesh ∧ Exact mesh D a z budget

theorem pair_eq (other : Word) :
    Installed.pair I other (Assembled.rows I bits data) =
      Binary.instanceWord other (endpoint I data I.initial) (endpoint I data I.final) := rfl

theorem printed_distance (i : NCLWord.Input) :
    Printed (Integral.compile (word i)) (MarkedBudget i.2) := by
  obtain ⟨d⟩ := standard.compiled_data i (drawing i)
  have t := Integral.mesh_transfer i
  obtain ⟨D,_,parsed,_⟩ := t.grid
  exact ⟨d.mesh.edges.length, Integral.writeMesh (word i), D,
    endpoint i.2 d i.2.initial, endpoint i.2 d i.2.final,
    (Integral.compile_spec i d).trans (pair_eq i.2 d _),
    t.grid,(designated i.2 d).transfer t parsed⟩

def UniformBudget (r b : Nat) : Prop :=
  ∃ y k, Path (Flip (Marked.valid I.nodes)) I.start y k ∧
    y I.marked ≠ I.start I.marked ∧ (12+2*r)*k + 18 ≤ b

theorem printed_uniform (i : NCLWord.Input) {r : Nat} (equal : Uniform i.2 r) :
    Printed (Integral.compile (word i)) (UniformBudget i.2 r) := by
  obtain ⟨k,mesh,D,a,z,eq,grid,geometry⟩ := printed_distance i
  exact ⟨k,mesh,D,a,z,eq,grid,geometry.reprice (fun b =>
    (instance_budget i.2 b).symm.trans (uniform_budget i.2 equal b))⟩

theorem printed_four (i : NCLWord.Input) (equal : Uniform i.2 4) :
    Printed (Integral.compile (word i)) (fun b =>
      ∃ y k, Path (Flip (Marked.valid i.2.nodes)) i.2.start y k ∧
        y i.2.marked ≠ i.2.start i.2.marked ∧ 20*k + 18 ≤ b) :=
  printed_uniform i equal

theorem all_pairs (i : NCLWord.Input) :
    ∃ (k : Nat) (mesh : Word) (D : BinaryTarget.Data)
        (N : (Sum (Fin i.1) Bool → Bool) → Masks.Mask k),
      Integral.compile (word i) = Binary.instanceWord mesh (N i.2.initial) (N i.2.final) ∧
      Integral.IntegerMesh mesh ∧ (∀ x y, Marked.models i.2.problem.cnf x →
        Marked.models i.2.problem.cnf y → N x = N y → x = y) ∧
      ∀ x y, Marked.models i.2.problem.cnf x → Marked.models i.2.problem.cnf y →
        Exact mesh D (N x) (N y) (Budget i.2.problem x y) := by
  obtain ⟨d⟩ := standard.compiled_data i (drawing i)
  have t := Integral.mesh_transfer i
  obtain ⟨D,_,parsed,_⟩ := t.grid
  have all (x y) (hx : Marked.models i.2.problem.cnf x) (hy : Marked.models i.2.problem.cnf y) :=
    canonical_integer i.2 d t parsed hx hy
  refine ⟨d.mesh.edges.length,Integral.writeMesh (word i),D,endpoint i.2 d,
    (Integral.compile_spec i d).trans (pair_eq i.2 d _),t.grid,?_,all⟩
  intro x y hx hy eq
  have net := all x y hx hy
  have h := (net.weak 0).mp (by rw [eq]; exact ⟨0,.refl _,Nat.le_refl _⟩)
  obtain ⟨k,p,le⟩ := h
  cases p with
  | refl => rfl
  | step => unfold cost at le; omega

end
end Bridge.Leaf
