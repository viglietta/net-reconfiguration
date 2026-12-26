import Bridge.MetricAdjust
import Bridge.LeafDistanceIntegral
import Bridge.IntegralAdjust

namespace Bridge.Metric.Adjust
open SingleCut Complexity ConvexUnfolding Leaf
open Emit.Fixed (word standard drawing)
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 600000

variable {bits : Word} {n : Nat} (I : Instance n) (data : Assembled.Data I bits)

abbrev port := mask I (Installed.table I (Assembled.rows I bits data))

theorem exact_budget :
    Exact bits data.raw (port I data false) (port I data true) (Budget I) := by
  have lo (b : Nat) (p : Within (Weak bits) (port I data false) (port I data true) b) :
      Budget I b := by
    obtain ⟨k,h,le⟩ := p
    obtain ⟨l,walk,lim⟩ := down (I := I) (test := valid .weak bits)
      (t := Pivot.tbl I data.body) (Pivot.official I data.body)
      (Leaf.lower I data) (Leaf.upper I data .weak) h
    exact ⟨l,walk,Nat.le_trans lim le⟩
  have hi (b : Nat) (p : Budget I b) :
      Within (StrictLeaf bits data.raw) (port I data false) (port I data true) b := by
    obtain ⟨k,h,le⟩ := p
    exact ⟨k + 10,up (I := I) (test := valid .strict bits)
      (t := Pivot.tbl I data.body) (Pivot.numbered I data.body) (Leaf.upper I data .strict) h,le⟩
  exact ⟨data.read,
    (net_iff Rat .strict _ _).mp (Leaf.upper I data .strict _ _ (fits I false)),
    (net_iff Rat .strict _ _).mp (Leaf.upper I data .strict _ _ (fits I true)),
    fun b => ⟨lo b,fun p => (hi b p).mono forget⟩,
    fun b => ⟨fun p => lo b (p.mono forget), hi b⟩⟩

def Two {m : Nat} (a z : Masks.Mask m) : Prop :=
  ∃ e f : Fin m, e ≠ f ∧ ∀ k, a k = true ∧ z k = false ↔ k = e ∨ k = f

theorem two (s : Bool) : Two (port I data s) (port I data (!s)) :=
  ⟨_,_,two_cuts I (Installed.table I (Assembled.rows I bits data)) s⟩

def Printed (w : Word) (budget : Nat → Prop) : Prop :=
  ∃ (k : Nat) (mesh : Word) (D : BinaryTarget.Data) (a z : Masks.Mask k),
    w = Binary.instanceWord mesh a z ∧ Integral.IntegerMesh mesh ∧
    Two a z ∧ Two z a ∧ Exact mesh D a z budget

theorem pair_eq (other : Word) :
    Integral.Adjust.pair I other (Assembled.rows I bits data) =
      Binary.instanceWord other (port I data false) (port I data true) := rfl

theorem printed_distance (i : NCLWord.Input) :
    Printed (Integral.Adjust.compile (word i)) (MarkedBudget i.2) := by
  obtain ⟨d⟩ := standard.compiled_data i (drawing i)
  have t := Integral.mesh_transfer i
  obtain ⟨D,_,parsed,_⟩ := t.grid
  exact ⟨d.mesh.edges.length, Integral.writeMesh (word i), D,
    port i.2 d false, port i.2 d true,
    (Integral.Adjust.compile_spec i d).trans (pair_eq i.2 d _),t.grid,
    two i.2 d false,two i.2 d true,((exact_budget i.2 d).reprice (budget i.2)).transfer t parsed⟩

theorem printed_uniform (i : NCLWord.Input) {r : Nat} (equal : Uniform i.2 r) :
    Printed (Integral.Adjust.compile (word i)) (fun b =>
      ∃ y k, Path (Flip (Marked.valid i.2.nodes)) i.2.start y k ∧
        y i.2.marked ≠ i.2.start i.2.marked ∧ (12+2*r)*k + 28 ≤ b) := by
  obtain ⟨m,mesh,D,a,z,eq,grid,left,right,g⟩ := printed_distance i
  exact ⟨m,mesh,D,a,z,eq,grid,left,right,g.reprice (uniform_budget i.2 equal)⟩

theorem printed_four (i : NCLWord.Input) (equal : Uniform i.2 4) :
    Printed (Integral.Adjust.compile (word i)) (fun b =>
      ∃ y k, Path (Flip (Marked.valid i.2.nodes)) i.2.start y k ∧
        y i.2.marked ≠ i.2.start i.2.marked ∧ 20*k + 28 ≤ b) :=
  printed_uniform i equal

end
end Bridge.Metric.Adjust
