import Bridge.GuardReach
import ConvexUnfolding.Nets.Unfoldings.GraphRigidity

namespace Bridge.Disk
open ConvexUnfolding TriangleSemantics PlaneRigidity MaskAdapter
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.AffineNormalization
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionI.H1Cert

variable {M : Mesh} {b : Block} (c : Obstruction.Copy M b) (h : List Bool)

structure Fit (q r : Nat → Triangle Rat) : Prop where
  metric : ∀ i, i < templateFaces.length → ∀ k l : Fin 3,
    sq (sub (corner (q i) l) (corner (q i) k)) =
      sq (sub (corner (r i) l) (corner (r i) k))
  hinge : ∀ i j, Link c h i j → ∃ a b d e : Fin 3, d ≠ e ∧
    corner (q i) a = corner (q j) d ∧ corner (q i) b = corner (q j) e ∧
    corner (r i) a = corner (r j) d ∧ corner (r i) b = corner (r j) e ∧
    Opposite (corner (q j) d) (corner (q j) e)
      (corner (q i) (remaining a b)) (corner (q j) (remaining d e)) ∧
    Opposite (corner (r j) d) (corner (r j) e)
      (corner (r i) (remaining a b)) (corner (r j) (remaining d e))

variable {c h} {q r : Nat → Triangle Rat}

theorem atZero : 0 < templateFaces.length := by decide +kernel

theorem Fit.gram (a : Fit c h q r) : RootGram (r 0) (q 0) :=
  rootGram_of_corner_metrics _ _ (a.metric 0 atZero)

theorem Fit.common (a : Fit c h q r) (conn : b.Joined M h) (nd : Nondegenerate (r 0))
    (j : Nat) (hj : j < templateFaces.length) :
    q j = mapTriangle (normalize (r 0) (q 0)) (r j) :=
  hinge_graph_normalize _ (Link c h) q r 0 atZero nd a.metric
    (fun i k edge => ⟨edge.2.1,a.hinge i k edge⟩) j (reachable c h conn j hj)

end Bridge.Disk
