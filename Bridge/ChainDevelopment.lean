import Bridge.ChainChartFaces
import Bridge.GuardTree
import ConvexUnfolding.Nets.TheoremT.ReferenceDevelopment
import ConvexUnfolding.Nets.Unfoldings.CandidateSoundness

private def sourceAttribution : String :=
  "Copyright (c) 2026 Robert D. Barish. Apache-2.0. Modified for single-cut exchanges. See LICENSE-Barish."

namespace Bridge.Chain.Cuts
open ConvexUnfolding MaskAdapter TriangleSemantics PlaneRigidity
open RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate
open CanonicalTreeUnfolding SectionI.TheoremT SectionI.Fib.CT SectionI.PropW
open SectionJ.TheoremT (reference_development realizes_flat_edges)
open SectionJ.Fib (RefTreeGeometry)
open DeterministicTreeChecker (parent left right candidate)
open SingleCut

noncomputable section
variable {ι : Type} {d : Problem ι} {p q L : Nat} {D : BinaryTarget.Data} {M : Mesh}
  {mask : List Bool}

def points (d : Problem ι) (p q : Nat) (H : Nat → Rat) :=
  Patch.positions d (footprint d H) p q

theorem flat_corner (D : BinaryTarget.Data) (M : Mesh) (mask : List Bool)
    (P : Nat → RationalArea.Q3) (i : Nat) (k : Fin 3) :
    corner (Holonomy.tri P (labs D M mask) i) k = GuardTree.flat D M mask P i k := by
  rcases MaskPermutation.fin3_cases k with rfl|rfl|rfl <;> rfl

theorem tree_glued (D : BinaryTarget.Data) (mesh : MeshValid M)
    (route : RouteValid M mask (traversal M mask)) (P : Nat → RationalArea.Q3) :
    let I := trIn M mask
    TreeGlued I.length (parent I) (left I) (right I) (Holonomy.tri P (labs D M mask)) := by
  intro I i lo hi
  have valid : DeterministicTreeChecker.InputValid I := records_valid M mask _ mesh route
  obtain ⟨a,b⟩ := labels_glued D mesh route i lo hi
  refine ⟨(valid.2.2 i lo hi).1,?_,?_⟩
  · rw [flat_corner]
    exact congrArg (Holonomy.pos P) a
  · rw [flat_corner]
    exact congrArg (Holonomy.pos P) b

theorem development (reg : RegisteredPatch.Body D M (Sequence.flags d) id)
    (route : RouteValid M mask (traversal M mask)) (fine : Precision d p q L)
    (H : Nat → Rat) :
    let I := trIn M mask
    let P := points d p q H
    let X := candidate I
    let heights := GuardTree.height D M mask P
    ∃ Lay : Nat → Triangle Rat,
      Unfolding I X ∧ RefTreeGeometry I (GuardTree.flat D M mask P) Lay ∧
      FirstOrderField I.length (parent I) (left I) (right I) Lay heights
        (calculate M mask Lay heights) ∧
      (Lay 0).a = (0,0) ∧ (∀ i, i < I.length → Nondegenerate (Lay i)) ∧
      (∀ i, i < I.length → (0 < orient (Lay i).a (Lay i).b (Lay i).c ↔
                            0 < orient (X i).a (X i).b (X i).c)) := by
  intro I P X heights
  have mesh := (HullEdgeIncidence.meshFromData_decomposition D M reg.mesh).2.2.2
  have valid : DeterministicTreeChecker.InputValid I := records_valid M mask _ mesh route
  have unfolded : Unfolding I X := SectionJ.Development.candidate_unfolding_of_valid I valid
  have bodyND (i : Nat) (hi : i < I.length) : Nondegenerate (X i) :=
    metric_nondegenerate _ _ (spatialData_valid _ _ (valid.2.1 i hi).2) (valid.2.1 i hi).2.1
      (develops_realizes _ _ _ (unfolded.2.1 i hi))
  let R := Holonomy.tri P (labs D M mask)
  have projected (i : Nat) (hi : i < I.length) : Nondegenerate (R i) :=
    chart_nondegenerate reg route fine H ⟨footprint d H,fun _ => [],fun _ _ => 0,
      fun _ _ => (0,0)⟩ i hi
  obtain ⟨Lay,glued,metric,opp,anchor,nd,sign⟩ :=
    reference_development I.length (parent I) (left I) (right I) R X valid.1
      (tree_glued D mesh route P) (fun i lo hi => (valid.2.2 i lo hi).2.1)
      projected unfolded.1 unfolded.2.2 bodyND
  refine ⟨Lay,unfolded,⟨glued,?_,opp⟩,field D mesh route Lay (fun v => (P v).z) glued nd,
    anchor,nd,sign⟩
  intro i hi k l
  rw [← flat_corner,← flat_corner]
  exact realizes_flat_edges _ _ (metric i hi) l k

end
end Bridge.Chain.Cuts
