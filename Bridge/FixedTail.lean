import Bridge.Concrete
import Bridge.FixedAnchors
import Bridge.FixedAreas

namespace Bridge.Concrete
open ConvexUnfolding BinaryTarget SectionI Val RationalArea
open SingleCut Padded GuardReady GuardErrors
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 260000

variable {n : Nat} (I : Instance n) (p q H k : Nat)

def tail (v : Nat) :=
  scaleZ (Con.squeezeOf k) (FixedPhysical.point (count I.problem) (FixedReference.J I)
    (T I.problem) H k (v-count I.problem))

def unscale (k : Nat) (P : Q3) : Q3 := ⟨P.x,P.y,P.z / Con.squeezeOf k⟩

def corrected (i : Nat) := unscale k (vertex I p q k (tail I H k) i)

abbrev certificate :=
  FixedPhysical.cert (count I.problem) (FixedReference.J I) (T I.problem) H

abbrev exteriorArea :=
  FixedPhysical.area (count I.problem) (FixedReference.J I) (T I.problem) H k

theorem unscale_scale (a : Q3) : unscale k (scaleZ (Con.squeezeOf k) a) = a := by
  unfold unscale scaleZ
  rw [Rat.mul_comm,Rat.mul_div_cancel (Rat.ne_of_gt (squeezeOf_pos k))]

theorem scale_unscale (a : Q3) : scaleZ (Con.squeezeOf k) (unscale k a) = a := by
  unfold unscale scaleZ
  rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (squeezeOf_pos k))]

theorem column_value (i : Nat) (hi : i < 3 + count I.problem) :
    corrected I p q H k i =
      unscale k (Correct.vertex I.problem p q (Con.squeezeOf k) i) := by
  rw [corrected,vertex,Correct.positions,ite_eq_left hi]

theorem shifted (v : Nat) (hv : v < 901) :
    pointAt (physical I p q k (tail I H k)) (HullLabels.shift (Sequence.flags I.problem) v) =
      scaleZ (Con.squeezeOf k) (FixedPhysical.point (count I.problem) (FixedReference.J I)
        (T I.problem) H k v) := by
  have addr : HullLabels.shift (Sequence.flags I.problem) v =
      if v < 3 then v else v + count I.problem := by
    change Chain.Cuts.fixed I.problem v = _
    rw [Chain.Cuts.fixed_value]
  by_cases small : v < 3
  · rw [FixedPhysical.anchor _ _ _ _ k v small,←FixedPhysical.chart_shift H I p q v hv,
      addr,ite_eq_left small]
    rw [chart,Chain.Cuts.points,Chain.Patch.positions,ite_eq_left (by omega : v < 3+count I.problem)]
    have num : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases num with rfl|rfl|rfl
    · rw [(roots I p q k (tail I H k)).1,Chain.Patch.left]
      simp only [SectionC.SourceCurvatureCycle.origin,scaleZ,Rat.mul_zero]
    · rw [(roots I p q k (tail I H k)).2,Chain.Patch.right]
      simp only [SectionC.SourceCurvatureCycle.port,scaleZ,Rat.mul_zero]
    · rw [read_point I p q k _ (by omega : 2 < 901+count I.problem),
        vertex,Correct.positions,ite_eq_left (by omega : 2 < 3+count I.problem)]
      simp only [Chain.Patch.vertex,Correct.vertex,ite_true,
        SectionC.SourceReferenceGradients.samplePoint,scaleZ,Rat.mul_zero]
  · rw [addr,ite_eq_right small,read_point I p q k _ (by omega : v + count I.problem < 901+count I.problem),
      vertex,Correct.positions,ite_eq_right (by omega : ¬v + count I.problem < 3+count I.problem),
      tail,Nat.add_sub_cancel]

theorem metric {A : Nat} (hd : (certificate I H).domain ≤ 2*k) (ha : (certificate I H).error ≤ A)
    (enough : Enough (faces I) (bits I p q H) A k (Disk.digits (2*count I.problem)))
    (column : ∀ i, i < 3+count I.problem →
      VBounded (sub3 (corrected I p q H k i) (chart I p q H i)) (deviation A k)) :
    Metric I p q H k (tail I H k) A (corrected I p q H k) := by
  refine ⟨enough,?_,fun _ _ => (scale_unscale k _).symm⟩
  intro i hi
  by_cases h : i < 3+count I.problem
  · exact column _ h
  · let v := i - count I.problem
    have hv : v < 901 := by unfold v; omega
    have addr : HullLabels.shift (Sequence.flags I.problem) v = i := by
      change Chain.Cuts.fixed I.problem v = _
      rw [Chain.Cuts.fixed_value,ite_eq_right (by unfold v; omega)]
      unfold v; omega
    have a := shifted I p q H k v hv
    rw [addr,read_point I p q k _ hi] at a
    have e := FixedPhysical.chart_shift H I p q v hv
    rw [addr] at e
    rw [corrected,a,unscale_scale,e]
    exact FixedPhysical.near _ _ _ _ hd ha _ hv

theorem areas (hd : (certificate I H).domain ≤ 2*k) (u : Column.Triangle → Rat)
    (column : ∀ t ∈ ColumnFaces.faces (Sequence.flags I.problem),
      HullTriangles.Exact (physical I p q k (tail I H k)) t (u t)) :
    HullTriangles.Areas (Sequence.flags I.problem) (physical I p q k (tail I H k))
      u (exteriorArea I H k) :=
  ⟨column,FixedPhysical.exterior (count I.problem) (FixedReference.J I) (T I.problem) H
    hd _ _ (shifted I p q H k)⟩

end
end Bridge.Concrete
