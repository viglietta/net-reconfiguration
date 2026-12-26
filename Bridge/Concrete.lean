import Bridge.ReferenceShell
import Bridge.EmitCorrect
import Bridge.EmitBits

namespace Bridge.Concrete
open ConvexUnfolding BinaryTarget MaskAdapter SectionI Val RationalArea
open SingleCut Padded GuardReady GuardErrors
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 560000
variable {n : Nat} (I : Instance n) (p q H k : Nat) (outside : Nat → Q3)

abbrev vertex := Correct.positions I.problem p q (Con.squeezeOf k) outside
def physical := (List.range (901+count I.problem)).map (vertex I p q k outside)
def bits := (Emit.points (Chart.table I p q H)).length
def faces := 2*count I.problem + 1 + 1797

theorem read_point {i : Nat} (hi : i < 901 + count I.problem) :
    pointAt (physical I p q k outside) i = vertex I p q k outside i := by
  simp [pointAt,physical,List.getD_eq_getElem?_getD,hi]

theorem at_source (v : Point I.problem) :
    vertex I p q k outside (Sequence.num I.problem v) =
      Correct.point I.problem p q (Con.squeezeOf k) v := by
  rw [vertex,Correct.positions,ite_eq_left (Sequence.bound I.problem v),Correct.decode]

theorem roots :
    pointAt (physical I p q k outside) 0 = SectionC.SourceCurvatureCycle.origin ∧
    pointAt (physical I p q k outside) 1 = SectionC.SourceCurvatureCycle.port := by
  constructor
  · rw [read_point _ _ _ _ _ (by omega : 0 < 901 + count I.problem),
      ← Sequence.left I.problem,at_source]
    rfl
  · rw [read_point _ _ _ _ _ (by omega : 1 < 901 + count I.problem),
      ← Sequence.right I.problem,at_source]
    rfl

theorem face_count {D : Data} {M : Mesh}
    (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id) :
    M.faces.length = faces I := by
  have h := reg.labels.length_eq
  rw [(HullEdgeIncidence.meshFromData_decomposition _ _ reg.mesh).2.1]
  simp only [RegisteredPatch.allLabels,faceLabels,List.length_append,List.length_map,
    List.length_range,ColumnFaces.count,ColumnFaces.number,Sequence.flags_count] at h
  rw [List.length_map]
  exact h

structure Metric (A : Nat) (Q : Nat → Q3) : Prop where
  enough : Enough (faces I) (bits I p q H) A k (Disk.digits (2*count I.problem))
  near : ∀ i, i < 901 + count I.problem →
    VBounded (sub3 (Q i) (chart I p q H i)) (deviation A k)
  actual : ∀ i, i < 901 + count I.problem →
    vertex I p q k outside i = scaleZ (Con.squeezeOf k) (Q i)

variable {I p q H k outside} {A : Nat} {Q : Nat → Q3}
  {D : Data} {M : Mesh} {L : Nat}

theorem Metric.close (m : Metric I p q H k outside A Q)
    (e : points D = physical I p q k outside) :
    Close D (chart I p q H) Q (bits I p q H) A k := by
  have lim (i : Nat) (hi : i < (points D).length) : i < 901 + count I.problem := by
    simpa only [e,physical,List.length_map,List.length_range] using hi
  refine ⟨?_,fun i hi => m.near i (lim i hi),?_⟩
  · intro i hi
    have h : i < (Chart.table I p q H).length := by
      simpa only [Chart.table,List.length_map,List.length_range] using lim i hi
    rw [← Chart.at_index I p q H h]
    exact Emit.points_bits _ _ h
  · intro i hi
    rw [e,read_point I p q k outside (lim i hi)]
    exact m.actual i (lim i hi)

theorem base (e : points D = physical I p q k outside) : Chain.Cuts.unit_base D := by
  rw [Chain.Cuts.unit_base,e,(roots I p q k outside).1,(roots I p q k outside).2]
  decide +kernel

theorem Metric.hull (m : Metric I p q H k outside A Q) :
    HullTransfer.Close (Chart.table I p q H) (physical I p q k outside) (bits I p q H) A k := by
  let fs := Sequence.flags I.problem
  let a : FacetLabel → Rat := fun _ => 0
  have e := HullBody.positions fs (physical I p q k outside) a
  have c := m.close e
  have len : (points (HullBody.data fs (physical I p q k outside) a)).length =
      (Chart.table I p q H).length := by
    rw [e]; simp [physical,Chart.table]
  have hull := c.hull _ len (fun _ hi => (Chart.at_index I p q H hi).symm) m.enough
  rw [e] at hull
  exact hull

theorem Metric.corners (m : Metric I p q H k outside A Q)
    (fine : Chain.Precision I.problem p q L)
    (e : points D = physical I p q k outside)
    (reg : RegisteredPatch.Body D M (Sequence.flags I.problem) id) :
    FixedReference.CornersMatch H I reg.join reg.attachment := by
  exact corners_match I reg fine (base e) (m.close e)
    (by rw [face_count I reg]; exact m.enough) _

theorem Metric.supports (m : Metric I p q H k outside A Q)
    (fine : Chain.Precision I.problem p q L) :
    HullTriangles.Supports (Sequence.flags I.problem) (physical I p q k outside) :=
  m.hull.supports (Chart.length I p q H) (Chart.supports I p q H fine)

end
end Bridge.Concrete
