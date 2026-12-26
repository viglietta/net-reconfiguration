import Bridge.EmitFinish
import Bridge.ApexActual
import Bridge.ColumnAreas
import Bridge.ColumnMetric
import Bridge.ChainRootData

namespace Bridge.Emit.Fixed.Tuning
open ConvexUnfolding BinaryTarget MaskAdapter SingleCut
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 650000
variable (s : Tuning) (I : Input)

theorem metric : s.Metric I := by
  have h := s.bounds I
  exact Concrete.full_metric I.2 _ _ _ _ (s.fine I) (s.apexA I) (s.apexK I)
    h.domain h.error h.side
    (fun l => (Correct.apex_actual I.2.problem (s.fine I) h.joint h.jointK
      (s.exactness I) (s.apexA I) (s.apexK I) l).2)

theorem supports : HullTriangles.Supports (Sequence.flags I.2.problem) (s.vertices I) :=
  (s.metric I).supports (s.fine I)

abbrev fixedArea := Concrete.exteriorArea I.2 (s.H I) (s.k I)

theorem area_exists : ∃ U, s.Areas I U (s.fixedArea I) := by
  have h := s.bounds I
  exact Concrete.rational_areas I.2 _ _ _ _ (s.fine I) h.joint h.jointK (s.exactness I)
    h.domain (fun l => (Correct.apex_actual I.2.problem (s.fine I) h.joint h.jointK
      (s.exactness I) (s.apexA I) (s.apexK I) l).1)

def movingArea := (s.area_exists I).choose

theorem areas : s.Areas I (s.movingArea I) (s.fixedArea I) := (s.area_exists I).choose_spec

abbrev Registered (M : Mesh) := s.Body I (s.movingArea I) (s.fixedArea I) M

def writeMesh (w : Complexity.Word) := Emit.Facet.mesh (s.constructor w)

theorem writeMesh_poly : Complexity.PolyTime s.writeMesh :=
  Complexity.polyTime_comp (g:=Emit.Facet.mesh) (f:=s.constructor)
    Emit.Facet.mesh_poly s.constructor_poly

theorem accepted : ∃ M, BinaryTarget.parseMesh (s.writeMesh (word I)) = some M ∧
    s.Registered I M := by
  have near := (s.metric I).hull
  have len := Chart.length I.2 (s.p I) (s.q I) (s.H I)
  have chart := Chart.supports I.2 (s.p I) (s.q I) (s.H I) (s.fine I)
  have exactTable := HullTriangles.geometry _ _ _ _ (near.same.trans len)
    (s.supports I) (s.areas I)
  rw [writeMesh,s.constructor_spec,Emit.Facet.hull_spec exactTable]
  exact near.accepted len chart (s.areas I)

def Reverse : Prop :=
  ∀ {M : Mesh} (b : s.Registered I M),
    Chain.Cuts.Windows I.2 b (s.p I) (s.q I) (s.H I) (s.C I) (s.A I) (s.k I) (s.f I)

abbrev Forward := s.Draw I (s.movingArea I) (s.fixedArea I)

theorem roots_of_windows (w : s.Reverse I) :
    s.Roots I (s.movingArea I) (s.fixedArea I) := by
  intro M b
  have pts := s.positions I (s.movingArea I) (s.fixedArea I)
  have base := Concrete.base pts
  have close := (s.metric I).close pts
  have enough := (s.bounds I).root
  rw [← Concrete.face_count I.2 b] at enough
  exact Chain.Cuts.root_data I.2 b (s.fine I) base close enough _ _
    (Sequence.agree _ _ _ (RowsFromFrame.atEdges (ExteriorFrame.frame b.join) (ExteriorRoute.outside b.join)
      I.2 rfl)) (w b)

theorem of_developments
    (windows : ∀ G : NCLGraph.Graph, s.Reverse ⟨_,G.I⟩)
    (drawings : ∀ G : NCLGraph.Graph, s.Forward ⟨_,G.I⟩) :
    Assembled.PointConstruction := by
  apply s.complete
  intro G
  let i : Input := ⟨_,G.I⟩
  exact ⟨⟨s.metric i,s.movingArea i,s.fixedArea i,s.areas i,
    s.roots_of_windows i (windows G),drawings G⟩⟩

end
end Bridge.Emit.Fixed.Tuning
