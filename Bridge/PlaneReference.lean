import Bridge.PlaneTransfer

namespace Bridge.Forward
open ConvexUnfolding MaskAdapter MaskPermutation TriangleSemantics PlaneRigidity
open SectionI SectionI.PropW SectionI.TheoremT SectionI.Val
open SectionC.DyadicBounds SectionC.CircuitBounds RationalArea
open RationalTreeDevelopment RationalDevelopmentCertificate
open SingleCut Chain.Cuts GuardErrors Lean.Grind
noncomputable section
set_option maxHeartbeats 650000
open SectionD.SourceFanReferenceSupport Chain.Patch
open BinaryTarget (pointAt)

theorem determinant (u v w n : Q3) (up : n.z = 1) (a : dot3 u n = 0)
    (b : dot3 v n = 0) : det3 u v w = (cross3 u v).z * dot3 w n := by
  simp only [dot3,up] at a b
  have uz : u.z = -(u.x*n.x + u.y*n.y) := by grind only
  have vz : v.z = -(v.x*n.x + v.y*n.y) := by grind only
  simp only [det3,dot3,cross3,uz,vz,up]
  grind only

def faceLift (pt : Nat → Q3) (t : Column.Triangle) : Lift := fun k => pt (ids t k)

variable {n : Nat} (I : Instance n) (p q H : Nat)
    {L : Nat} {t : Column.Triangle}

abbrev listed (f : Column.Triangle) := f ∈ ColumnFaces.faces (Sequence.flags I.problem)

theorem chart_entry (m : listed I t) {v : Nat} (c : Column.corner t v) :
    pointAt (Chart.table I p q H) v = vertex I.problem p q v ∧
    v < (Chart.table I p q H).length := by
  have hi := (coherent _).below t ((ColumnFaces.face_iff _ _).mp m) v c
  rw [Column.size] at hi
  have sz := Sequence.flags_count I.problem
  have bound : v < (Chart.table I p q H).length := by
    simp only [Chart.table,List.length_map,List.length_range]
    omega
  refine ⟨?_,bound⟩
  rw [Chart.at_index I p q H bound,GuardReady.chart,points,positions,
    ite_eq_left (by omega : v < 3 + Padded.count I.problem)]

theorem corner_id (t : Column.Triangle) (i : Fin 3) : Column.corner t (ids t i) := by
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem off_face (fine : Chain.Precision I.problem p q L) (m : listed I t)
    {v : Nat} (hv : v < (Chart.table I p q H).length) (miss : ¬ Column.corner t v) :
    level (faceLift (vertex I.problem p q) t) (pointAt (Chart.table I p q H) v) < 0 := by
  obtain ⟨out,_,support,_,_,lab,_,_,_⟩ := Roof.exterior I H fine
  obtain ⟨ha,ia⟩ := chart_entry I p q H m (v:=t.1) (.inl rfl)
  obtain ⟨hb,ib⟩ := chart_entry I p q H m (v:=t.2.1) (.inr (.inl rfl))
  obtain ⟨hc,ic⟩ := chart_entry I p q H m (v:=t.2.2) (.inr (.inr rfl))
  let F := Roof.upper I.problem p q t
  have hf := Roof.upper_support I.problem fine support t m _ (Chart.belongs I p q H lab hv)
  have inj := Chart.distinct I p q H fine support lab
  have lt : signedSide F (pointAt (Chart.table I p q H) v) < 0 := by
    have nz : signedSide F (pointAt (Chart.table I p q H) v) ≠ 0 := by
      intro eq
      apply miss
      rcases hf.2.mp eq with e|e|e
      · exact .inl (inj v _ hv ia (e.trans ha.symm))
      · exact .inr (.inl (inj v _ hv ib (e.trans hb.symm)))
      · exact .inr (.inr (inj v _ hv ic (e.trans hc.symm)))
    exact Rat.lt_of_le_of_ne hf.1 nz
  have pos := Roof.oriented I.problem fine m
  have ⟨_,left,right⟩ := Roof.incidence _ pos
  change det3 (sub3 F.p1 F.p0) (sub3 F.p2 F.p0)
    (sub3 (pointAt (Chart.table I p q H) v) F.p0) < 0
  rw [determinant (sub3 F.p1 F.p0) (sub3 F.p2 F.p0) _ F.normal rfl left right]
  have sign := Rat.mul_pos pos (show 0 < -signedSide F (pointAt (Chart.table I p q H) v)
    by grind only)
  change 0 < (cross3 (sub3 F.p1 F.p0) (sub3 F.p2 F.p0)).z *
    -dot3 (sub3 (pointAt (Chart.table I p q H) v) F.p0) F.normal at sign
  grind only
end
end Bridge.Forward
