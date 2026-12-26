import Bridge.IndexChart

namespace Bridge.Chart
open ConvexUnfolding SectionC SectionD RationalArea
open SectionH.FixedSupport SectionH.FixedSupport.Cert
open SectionI SectionI.Con.RefSem SectionI.FixedSupportCompletion SectionI.Val
open SectionC.HistoryPlan SectionC.FixedGuardData LiteralStellarBirth
open SourceReferenceGradients SourceCurvatureCycle SourceFanReferenceSupport
open PointwiseStellarAlgebra SingleCut Padded GuardReady Lean.Grind
set_option maxRecDepth 15000
set_option maxHeartbeats 730000
noncomputable section
variable {n : Nat} (I : Instance n) (p q H : Nat)
open BinaryTarget HullLabels HullTriangles Chain Chain.Patch

theorem cross {a b c : Q3} (h : Faces.orient a b c ≠ 0) :
    sq3 (cross3 (sub3 b a) (sub3 c a)) ≠ 0 := by
  intro e
  have z := (sq3_zero e).2.2
  apply h
  exact z

theorem fourth {a b c n : Nat} (h : 4 ≤ n) : ∃ v, v < n ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c := by
  by_cases h0 : 0 ≠ a ∧ 0 ≠ b ∧ 0 ≠ c
  · exact ⟨0,by omega,h0⟩
  by_cases h1 : 1 ≠ a ∧ 1 ≠ b ∧ 1 ≠ c
  · exact ⟨1,by omega,h1⟩
  by_cases h2 : 2 ≠ a ∧ 2 ≠ b ∧ 2 ≠ c
  · exact ⟨2,by omega,h2⟩
  exact ⟨3,by omega,by omega,by omega,by omega⟩

variable {out : List EFacet} {L : Nat}

theorem row (fine : Precision I.problem p q L) (support : FixedSupports out)
    (lab : labelled I H out) (f : Facet) (a b c : Nat)
    (bounds : a < vertices (Sequence.flags I.problem) ∧
      b < vertices (Sequence.flags I.problem) ∧ c < vertices (Sequence.flags I.problem))
    (verts : f.p0 = chart I p q H a ∧ f.p1 = chart I p q H b ∧ f.p2 = chart I p q H c)
    (pos : Faces.orient f.p0 f.p1 f.p2 ≠ 0)
    (ok : VertexSupport f (fixedPoints out ++
      (Sequence.order I.problem).map (point I.problem p q))) :
    StrictTri (table I p q H) a b c := by
  rw [← length I p q H] at bounds
  obtain ⟨ha,hb,hc⟩ := bounds
  have ua := verts.1.trans (at_index I p q H ha).symm
  have ub := verts.2.1.trans (at_index I p q H hb).symm
  have uc := verts.2.2.trans (at_index I p q H hc).symm
  apply strictTri_of_signedSide _ _ _ _ ha hb hc f ua ub uc
  · rw [← ua,← ub,← uc]
    exact cross pos
  · exact fun i hi => ok _ (belongs I p q H lab hi)
  · exact distinct I p q H fine support lab
  · exact fourth (by simp only [table,List.length_map,List.length_range]; omega)

theorem upper_row (fine : Precision I.problem p q L) (support : FixedSupports out)
    (lab : labelled I H out) {f : Column.Triangle}
    (m : f ∈ ColumnFaces.faces (Sequence.flags I.problem)) :
    StrictTri (table I p q H) f.1 f.2.1 f.2.2 := by
  have bounds := (HullTriangles.corners (Sequence.flags I.problem)).1 f m
  have eq (v : Nat) (c : Column.corner f v) :
      vertex I.problem p q v = chart I p q H v := by
    have hi := (coherent _).below f ((ColumnFaces.face_iff _ _).mp m) v c
    rw [Column.size] at hi
    have size := Sequence.flags_count I.problem
    rw [chart,Cuts.points,positions,ite_eq_left (by omega : v < 3+count I.problem)]
  apply row I p q H fine support lab (Roof.upper I.problem p q f) _ _ _ bounds
  · exact ⟨eq _ (.inl rfl),eq _ (.inr (.inl rfl)),eq _ (.inr (.inr rfl))⟩
  · exact Rat.ne_of_gt (Roof.oriented I.problem fine m)
  · exact Roof.upper_support I.problem fine support f m

end
end Bridge.Chart
