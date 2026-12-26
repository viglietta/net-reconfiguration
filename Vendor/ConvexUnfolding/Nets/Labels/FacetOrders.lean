module

public import ConvexUnfolding.Nets.Labels.RecordLabels
public import ConvexUnfolding.Nets.TheoremT.PermutedFacet

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact composition of sorted and traversal corner orders

The sorting permutation acts on the original facet corners, followed by the
record's traversal permutation. These helpers retain the original expression
facet and transport only its corner values.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Labels

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionC
open ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionJ.TheoremT

def labelAt (q : HistoryPlan.Labels) (k : Fin 3) : Nat :=
  if k.val = 0 then q.1 else if k.val = 1 then q.2.1 else q.2.2

def exprAt (f : LiteralStellarBirth.EFacet) (k : Fin 3) : ExprSafety.E3 :=
  if k.val = 0 then f.p0 else if k.val = 1 then f.p1 else f.p2

/-- The three corner values of a facet, with its normal omitted. -/
def facetTriangle (f : PointwiseStellarAlgebra.Facet) : SpatialTriangle := ⟨f.p0,f.p1,f.p2⟩

def physicalFacetTriangle (s : Rat) (f : PointwiseStellarAlgebra.Facet) : SpatialTriangle :=
  ⟨SectionB.RationalCircuitIdentities.physicalPoint s f.p0,
    SectionB.RationalCircuitIdentities.physicalPoint s f.p1,
    SectionB.RationalCircuitIdentities.physicalPoint s f.p2⟩

/-- The new corner `k` first passes through `q`, then through `p`. -/
def composeOrder (p q : Order) : Order := fromPair (p.index q.first) (p.index q.second)

theorem composeOrder_index (p q : Order) (k : Fin 3) :
    (composeOrder p q).index k = p.index (q.index k) := by
  cases p <;> cases q <;> rcases fin3_cases k with rfl | rfl | rfl <;> rfl

theorem sort_order (q : HistoryPlan.Labels) :
    ∃ p : Order, ∀ k : Fin 3, Strong.BodyFacets.labAt (Con.sortLabel q) k = labelAt q (p.index k) := by
  obtain ⟨a,b,c⟩ := q
  rcases Val.sortLabel_cases a b c with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ |
    ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · refine ⟨.abc, ?_⟩
    intro k
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp [Strong.BodyFacets.labAt, labelAt, Order.index, Order.first, Order.second, Order.third, h1,h2,h3]
  · refine ⟨.acb, ?_⟩
    intro k
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp [Strong.BodyFacets.labAt, labelAt, Order.index, Order.first, Order.second, Order.third, h1,h2,h3]
  · refine ⟨.bac, ?_⟩
    intro k
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp [Strong.BodyFacets.labAt, labelAt, Order.index, Order.first, Order.second, Order.third, h1,h2,h3]
  · refine ⟨.bca, ?_⟩
    intro k
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp [Strong.BodyFacets.labAt, labelAt, Order.index, Order.first, Order.second, Order.third, h1,h2,h3]
  · refine ⟨.cab, ?_⟩
    intro k
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp [Strong.BodyFacets.labAt, labelAt, Order.index, Order.first, Order.second, Order.third, h1,h2,h3]
  · refine ⟨.cba, ?_⟩
    intro k
    rcases fin3_cases k with rfl | rfl | rfl <;>
      simp [Strong.BodyFacets.labAt, labelAt, Order.index, Order.first, Order.second, Order.third, h1,h2,h3]

/-- Expression evaluation commutes with every corner permutation. -/
theorem exprAt_value (p : Order) (f : LiteralStellarBirth.EFacet) (u : Rat) (k : Fin 3) :
    (exprAt f (p.index k)).value u = spatialCorner (facetTriangle (permValue p (f.value u))) k := by
  cases p <;> rcases fin3_cases k with rfl | rfl | rfl <;> rfl

theorem physical_facet_corner (s : Rat) (f : PointwiseStellarAlgebra.Facet) (k : Fin 3) :
    spatialCorner (physicalFacetTriangle s f) k =
      SectionB.RationalCircuitIdentities.physicalPoint s (spatialCorner (facetTriangle f) k) := by
  rcases fin3_cases k with rfl | rfl | rfl <;> rfl

end ConvexUnfolding.SectionJ.Labels

#print axioms ConvexUnfolding.SectionJ.Labels.composeOrder_index
#print axioms ConvexUnfolding.SectionJ.Labels.sort_order
#print axioms ConvexUnfolding.SectionJ.Labels.exprAt_value
