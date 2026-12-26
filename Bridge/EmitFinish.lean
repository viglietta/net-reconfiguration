import Bridge.EmitAuto
import Bridge.PointCompiler

namespace Bridge.Emit.Fixed.Tuning
open ConvexUnfolding BinaryTarget MaskAdapter SingleCut
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
variable (s : Tuning) (I : Input)

abbrev vertices := Concrete.physical I.2 (s.p I) (s.q I) (s.k I)
  (Concrete.tail I.2 (s.H I) (s.k I))

abbrev Metric := Concrete.Metric I.2 (s.p I) (s.q I) (s.H I) (s.k I)
  (Concrete.tail I.2 (s.H I) (s.k I)) (s.A I)
  (Concrete.corrected I.2 (s.p I) (s.q I) (s.H I) (s.k I))

variable (U : Bridge.Column.Triangle → Rat) (V : Nat → Rat)

abbrev Areas := HullTriangles.Areas (Sequence.flags I.2.problem) (s.vertices I) U V

abbrev raw := HullBody.data (Sequence.flags I.2.problem) (s.vertices I)
  (HullTriangles.area (Sequence.flags I.2.problem) U V)

abbrev encoded := HullBody.word (Sequence.flags I.2.problem) (s.vertices I)
  (HullTriangles.area (Sequence.flags I.2.problem) U V)

abbrev Body (M : Mesh) :=
  RegisteredPatch.Body (s.raw I U V) M (Sequence.flags I.2.problem) id

theorem positions :
    BinaryTarget.points (s.raw I U V) = s.vertices I := HullBody.positions _ _ _

def Roots : Prop :=
  ∀ {M : Mesh} (b : s.Body I U V M),
    let p := b.join
    let o := ExteriorRoute.outside p
    ChainRoots.Data I.2.problem (Installed.table I.2 (Assembled.generated I.2 p o))
      (valid .weak (s.encoded I U V)) (Assembled.number I.2 (s.encoded I U V) p o)
      (s.p I) (s.q I) (s.L I)

def Draw : Prop :=
  ∀ {M : Mesh} (b : s.Body I U V M),
    let p := b.join
    let o := ExteriorRoute.outside p
    ∀ a j, Assembled.inRange I.2 p o a j →
      Assembled.Drawing M (RowConnectivity.word (ExteriorFrame.frame p) o I.2 rfl a j)

structure Requirements where
  metric : s.Metric I
  inner : Bridge.Column.Triangle → Rat
  outer : Nat → Rat
  areas : s.Areas I inner outer
  roots : s.Roots I inner outer
  draw : s.Draw I inner outer

def physical (h : s.Requirements I) :
    Assembled.Physical I.2 (s.constructor (word I)) where
  ref := Chart.table I.2 (s.p I) (s.q I) (s.H I)
  phys := s.vertices I
  prints := s.constructor_spec I
  C := s.C I
  A := s.A I
  k := s.k I
  near := h.metric.hull
  length := Chart.length I.2 _ _ _
  supports := Chart.supports I.2 _ _ _ (s.fine I)
  inner := h.inner
  outer := h.outer
  areas := h.areas
  geometry := by
    intro flags table raw M b
    exact ⟨⟨s.H I,h.metric.corners (s.fine I) (s.positions I h.inner h.outer) b,
      s.p I,s.q I,s.L I,h.roots b,h.draw b⟩⟩

theorem complete (h : ∀ G : NCLGraph.Graph, Nonempty (s.Requirements ⟨_,G.I⟩)) :
    Assembled.PointConstruction := by
  refine ⟨s.constructor,s.constructor_poly,?_⟩
  intro G
  obtain ⟨data⟩ := h G
  exact ⟨s.physical ⟨_,G.I⟩ data⟩

end
end Bridge.Emit.Fixed.Tuning
