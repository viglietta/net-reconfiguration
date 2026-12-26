module

public import ConvexUnfolding.Nets.TheoremT.ConBody
public import ConvexUnfolding.Development.MaskPermutation
public import ConvexUnfolding.Nets.Fibers.CutPerm

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Corollary T for each translated moving W edge

For corners `i,k,l` of one face, the carried point with weights `eᵢ+eₗ−eₖ`
is its corner `i` translated by the edge vector from `k` to `l`. These weights
have mass at most three and are admitted by the same `AdmW 4` bound used by
the canonical views. Reversing an axis exchanges `k` and `l`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.MaskPermutation ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.TheoremT

noncomputable section

def wVertexWeight (k : Fin 3) : Rat × Rat × Rat :=
  if k=0 then (1,0,0) else if k=1 then (0,1,0) else (0,0,1)

def wTranslatedWeight (i k l : Fin 3) : Rat × Rat × Rat :=
  let a := wVertexWeight i
  let b := wVertexWeight k
  let c := wVertexWeight l
  (a.1+c.1-b.1,a.2.1+c.2.1-b.2.1,a.2.2+c.2.2-b.2.2)

theorem w_vertex_admissible (i : Fin 3) : AdmW 4 (wVertexWeight i) := by
  unfold AdmW Bary
  rcases fin3_cases i with rfl|rfl|rfl <;> decide +kernel

theorem w_translated_admissible (i k l : Fin 3) : AdmW 4 (wTranslatedWeight i k l) := by
  unfold AdmW Bary
  rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases k with rfl|rfl|rfl <;>
    rcases fin3_cases l with rfl|rfl|rfl <;> decide +kernel

theorem w_carry_vertex (t : Triangle Rat) (i : Fin 3) : carry t (wVertexWeight i)=corner t i := by
  rcases fin3_cases i with rfl|rfl|rfl <;> apply Prod.ext <;>
    simp [carry,wVertexWeight,combination,corner] <;> grind

theorem w_carry_displacement (t : Triangle Rat) (i k l : Fin 3) :
    sub (carry t (wTranslatedWeight i k l)) (carry t (wVertexWeight i))=sub (corner t l) (corner t k) := by
  rw [← w_carry_vertex t l,← w_carry_vertex t k]
  unfold wTranslatedWeight carry combination sub
  apply Prod.ext <;> simp only [] <;> grind

def wMovingValue (X : Nat → Triangle Rat) (f g : Nat) (i j k l : Fin 3) : Rat :=
  det (sub (corner (X f) l) (corner (X f) k)) (sub (corner (X g) j) (corner (X f) i))

def wMovingDerivative (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (f g : Nat) (i j k l : Fin 3) : Rat :=
  det (sub (U f l) (U f k)) (sub (corner (L g) j) (corner (L f) i))+
    det (sub (corner (L f) l) (corner (L f) k)) (sub (U g j) (U f i))

theorem w_value_carried (X : Nat → Triangle Rat) (f g : Nat) (i j k l : Fin 3) :
    Dval X f g (wVertexWeight i) (wTranslatedWeight i k l) (wVertexWeight j)=wMovingValue X f g i j k l := by
  unfold Dval wMovingValue
  simp only [w_carry_displacement]
  rw [w_carry_vertex,w_carry_vertex]

private theorem w_corner_field (U : Nat → Fin 3 → Point Rat) (f : Nat) (k : Fin 3) :
    corner (cornerTri U f) k=U f k := by rcases fin3_cases k with rfl|rfl|rfl <;> rfl

theorem w_derivative_carried (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (f g : Nat) (i j k l : Fin 3) :
    D1val L U f g (wVertexWeight i) (wTranslatedWeight i k l) (wVertexWeight j)=wMovingDerivative L U f g i j k l := by
  unfold D1val wMovingDerivative
  simp only [w_carry_displacement]
  simp only [w_carry_vertex,w_corner_field]

/-- A positive zeroth-order gap or a positive first-order gap yields strict separation of the two actual corners. -/
theorem w_cort_moving (n : Nat) (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (C Γ : Rat)
    (hc : CorTF n X L U (AdmW 4) C Γ) (f g : Nat) (hf : f<n) (hg : g<n) (i j k l : Fin 3)
    (h : C<wMovingValue L f g i j k l ∨ (wMovingValue L f g i j k l=0 ∧ Γ<wMovingDerivative L U f g i j k l)) :
    0<wMovingValue X f g i j k l := by
  rw [← w_value_carried]
  rcases h with hs|⟨h0,hs⟩
  · apply hc.1 f g _ _ _ hf hg (w_vertex_admissible i) (w_translated_admissible i k l) (w_vertex_admissible j)
    rwa [w_value_carried]
  · apply hc.2 f g _ _ _ hf hg (w_vertex_admissible i) (w_translated_admissible i k l) (w_vertex_admissible j)
    · rwa [w_value_carried]
    · rwa [w_derivative_carried]

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_cort_moving
