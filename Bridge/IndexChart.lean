import Bridge.FixedCoordinates
import Bridge.ColumnDistinct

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
open BinaryTarget HullLabels Chain Chain.Patch

def table : List Q3 := (List.range (901 + count I.problem)).map (chart I p q H)

theorem length : (table I p q H).length = vertices (Sequence.flags I.problem) := by
  simp only [table,List.length_map,List.length_range,vertices,ColumnFaces.number,Sequence.flags_count]

theorem at_index {i : Nat} (hi : i < (table I p q H).length) :
    pointAt (table I p q H) i = chart I p q H i := by
  simp only [table,List.length_map,List.length_range] at hi
  simp [pointAt,table,List.getD_eq_getElem?_getD,hi]

theorem split_index {i : Nat} (hi : i < (table I p q H).length) :
    (∃ j, j < 901 ∧ i = shift (Sequence.flags I.problem) j) ∨
    ∃ v ∈ Sequence.order I.problem, i = Sequence.num I.problem v := by
  simp only [table,List.length_map,List.length_range] at hi
  by_cases low : i < 3
  · exact .inl ⟨i,by omega,by simp [shift,RegisteredPatch.fixed,low]⟩
  by_cases top : i < 3 + count I.problem
  · obtain ⟨v,hv⟩ := Sequence.cover I.problem i top (by omega)
    refine .inr ⟨v,?_,hv.symm⟩
    rcases List.mem_cons.mp (Sequence.listed I.problem v) with rfl|m
    · rw [Sequence.left] at hv; omega
    rcases List.mem_cons.mp m with rfl|m
    · rw [Sequence.right] at hv; omega
    exact m
  refine .inl ⟨i-count I.problem,by omega,?_⟩
  simp only [shift,RegisteredPatch.fixed,ColumnFaces.number,Sequence.flags_count,id_eq]
  split <;> omega

theorem at_source (v : Point I.problem) :
    chart I p q H (Sequence.num I.problem v) = point I.problem p q v :=
  physical I.problem _ _

variable {out : List EFacet} {L : Nat}

theorem belongs (lab : labelled I H out) {i : Nat} (hi : i < (table I p q H).length) :
    pointAt (table I p q H) i ∈ fixedPoints out ++
      (Sequence.order I.problem).map (point I.problem p q) := by
  rw [at_index I p q H hi]
  rcases split_index I p q H hi with ⟨j,hj,rfl⟩|⟨v,hv,rfl⟩
  · exact List.mem_append_left _ (exterior_mem I p q H lab hj)
  · rw [at_source]
    exact List.mem_append_right _ (List.mem_map_of_mem hv)

theorem distinct (fine : Precision I.problem p q L) (support : FixedSupports out)
    (lab : labelled I H out) :
    ∀ i j, i < (table I p q H).length → j < (table I p q H).length →
      pointAt (table I p q H) i = pointAt (table I p q H) j → i = j := by
  have sep {k : Nat} (hk : k < 901) {v : Point I.problem} (m : v ∈ Sequence.order I.problem) :
      chart I p q H (shift (Sequence.flags I.problem) k) ≠ chart I p q H (Sequence.num I.problem v) := by
    have nonpos := (support.2.2.2.2.2.2.2.1 _ (exterior_mem I p q H lab hk)).1.1
    rw [at_source]
    intro e
    unfold atFixed at nonpos
    rw [e] at nonpos
    have := Roof.positive_z I.problem fine m
    grind only
  intro i j hi hj eq
  rw [at_index I p q H hi,at_index I p q H hj] at eq
  rcases split_index I p q H hi with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;>
    rcases split_index I p q H hj with ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩
  · exact congrArg _ (exterior_inj I p q H support lab ha hb eq)
  · exact False.elim (sep ha hb eq)
  · exact False.elim (sep hb ha eq.symm)
  · rw [at_source,at_source] at eq
    exact congrArg _ (Roof.points_inj I.problem fine ha hb eq)

end
end Bridge.Chart
