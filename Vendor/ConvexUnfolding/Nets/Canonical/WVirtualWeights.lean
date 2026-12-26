module

public import ConvexUnfolding.Nets.Canonical.WMovingAxis
public import ConvexUnfolding.Nets.PropW.FieldRun

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Admissible carried vectors for the three actual virtual W rows

Scaling every virtual integer direction by `2⁻¹³⁰` gives barycentric
translations of mass at most four, even on the two very thin owner faces.
The carried translation is independent of its starting corner in every
layout. At the touching corner, its derivative depends only on the
difference between the two corner fields.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.TheoremT

noncomputable section

def wVScale : Rat := 1/2^130

def wVRawTriangle (g : Nat) : Triangle Rat := ⟨cpt fcA g 0,cpt fcA g 1,cpt fcA g 2⟩

def wVDirection (v : VRow) : Point Rat := ((v.2.2.2.2.1 : Rat),(v.2.2.2.2.2.1 : Rat))

def wVShift (v : VRow) (flip : Bool) : Rat × Rat × Rat :=
  let t := wVRawTriangle v.1
  let u := sub t.b t.a
  let d := sub t.c t.a
  let q := smul (if flip then -wVScale else wVScale) (wVDirection v)
  let β := pdet q d/pdet u d
  let γ := pdet u q/pdet u d
  (-β-γ,β,γ)

def wVWeight (v : VRow) (flip : Bool) (i : Fin 3) : Rat × Rat × Rat :=
  let a := wVertexWeight i
  let d := wVShift v flip
  (a.1+d.1,a.2.1+d.2.1,a.2.2+d.2.2)

theorem w_virtual_shift (t : Triangle Rat) (v : VRow) (flip : Bool) (i : Fin 3) :
    sub (carry t (wVWeight v flip i)) (carry t (wVertexWeight i))=carry t (wVShift v flip) := by
  unfold wVWeight carry combination sub
  apply Prod.ext <;> simp only [] <;> grind

private theorem w_virtual_admit (v : VRow) (flip : Bool) (i : Fin 3) :
    AdmW 4 (wVWeight v flip i) ↔
      (wVWeight v flip i).1+(wVWeight v flip i).2.1+(wVWeight v flip i).2.2=1 ∧
      (wVWeight v flip i).1.abs+(wVWeight v flip i).2.1.abs+(wVWeight v flip i).2.2.abs≤4 := Iff.rfl

theorem w_virtual_weight_admissible (v : VRow) (hv : v∈vrListA) (flip : Bool) (i : Fin 3) :
    AdmW 4 (wVWeight v flip i) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
  have h := List.mem_range.mp hj
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> cases flip <;>
    rcases fin3_cases i with rfl|rfl|rfl <;> rw [w_virtual_admit] <;> decide +kernel

theorem w_virtual_flat_vector (v : VRow) (hv : v∈vrListA) (flip : Bool) :
    carry (wVRawTriangle v.1) (wVShift v flip)=smul (if flip then -wVScale else wVScale) (wVDirection v) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
  have h := List.mem_range.mp hj
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> cases flip <;> decide +kernel

/-- At a common flat corner the derivative of the carried axis itself makes no contribution. -/
theorem w_virtual_derivative (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (a b : Nat) (i j : Fin 3) (v : VRow) (flip : Bool)
    (hc : corner (L b) j=corner (L a) i) :
    D1val L U a b (wVertexWeight i) (wVWeight v flip i) (wVertexWeight j)=
      det (carry (L a) (wVShift v flip)) (sub (U b j) (U a i)) := by
  unfold D1val
  simp only [w_virtual_shift]
  simp only [w_carry_vertex,hc]
  have hu (f : Nat) (k : Fin 3) : corner (cornerTri U f) k=U f k := by
    rcases fin3_cases k with rfl|rfl|rfl <;> rfl
  rw [hu,hu]
  unfold det sub
  grind

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_virtual_weight_admissible
#print axioms ConvexUnfolding.SectionJ.Canonical.w_virtual_flat_vector
#print axioms ConvexUnfolding.SectionJ.Canonical.w_virtual_derivative
