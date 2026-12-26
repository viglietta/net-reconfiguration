import WireData
import FlatSurface

namespace NetSpace.Triangle.Input

open ConvexUnfolding BinaryTarget RationalArea
open Bloom Spatial

noncomputable section

def vec (p : Q3) : V := Target.real (point p)

abbrev Face (x : Input) := Fin (x.n+1)

def triangle (x : Input) (f : x.Face) :=
  (MaskAdapter.faceAt x.mesh f.val).triangle

def bary (x : Input) (f : x.Face) (a b c : ℝ) : V :=
  a • vec (x.triangle f).a + b • vec (x.triangle f).b + c • vec (x.triangle f).c

def closedTriangle (x : Input) (f : x.Face) (p : V) :=
  ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ p = x.bary f a b c

def openTriangle (x : Input) (f : x.Face) (p : V) :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 1 ∧ p = x.bary f a b c

def Forms (x : Input) (plane : x.Face → V) (offset : x.Face → ℝ) :=
  ∀ f, ∃ k : ℝ, 0 < k ∧ k • toV (x.form.planes f).1 = plane f ∧
    k * ((x.form.planes f).2 : ℝ) = offset f

structure Normalized (x : Input) where
  plane : x.Face → V
  offset : x.Face → ℝ
  unit : ∀ f, Spatial.sq (plane f) = 1
  forms : x.Forms plane offset
  volume : ∃ p, ∀ f, dot (plane f) p < offset f
  edge : ∀ i f g, x.form.joins i f g →
    dot (plane f) (toV (x.form.pin i)) = offset f ∧
    dot (plane g) (toV (x.form.pin i)) = offset g

def Aligned (x : Input) (d : Solid x.n) :=
  ∀ i, ∃ e, x.form.joins e (d.tree.parent i) i.succ ∧ d.pin i = toV (x.form.pin e)

end
end NetSpace.Triangle.Input
