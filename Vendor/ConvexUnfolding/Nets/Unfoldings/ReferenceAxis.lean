module
public import ConvexUnfolding.Nets.Unfoldings.RowPullback
public import ConvexUnfolding.Nets.Fibers.FwdB2

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A strictly separating reference side in traversal corner order
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourcePairs
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
noncomputable section

def MarginedAxis (d : Rat) (A B : Triangle Rat) : Prop :=
  ∃ i j : Fin 3, (∀ k : Fin 3, 0≤orient (corner A i) (corner A j) (corner A k)) ∧
    ∀ k : Fin 3, d≤ -orient (corner A i) (corner A j) (corner B k)

def cornerWeight (k : Fin 3) : Wt := if k.val=0 then e0 else if k.val=1 then e1 else e2

theorem cornerWeight_mem (k : Fin 3) : cornerWeight k∈U3 := by
  rcases CP.fin3 k with rfl|rfl|rfl <;> decide +kernel

theorem carry_weight (t : Triangle Rat) (k : Fin 3) : carry t (cornerWeight k)=corner t k := by
  rcases CP.fin3 k with rfl|rfl|rfl
  · exact carry_e0 _
  · exact carry_e1 _
  · exact carry_e2 _

theorem weight_exhaustive (w : Wt) (h : w∈U3) : ∃ k, w=cornerWeight k := by
  simp only [U3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem axis_certificate (s t : Triangle Rat) (hs : Nondegenerate s) (hg : RootGram s t)
    (A B : Triangle Rat) (d r : Rat) (hax : MarginedAxis d A B) (Lay : Nat → Triangle Rat)
    (V : Nat → Fin 3 → Q2) (i j : Nat) (a b : Order)
    (ha : ∀ k, corner (Lay i) (a.index k)=normalize s t (corner A k))
    (hb : ∀ k, corner (Lay j) (b.index k)=normalize s t (corner B k)) :
    FwdB.CertAny Lay V (AdmW 4) i j d r := by
  let χ := orient t.a t.b t.c/orient s.a s.b s.c
  have hχ : χ=1 ∨ χ= -1 := normalize_sign s t hs hg
  have hsign : -χ=1 ∨ -χ= -1 := by rcases hχ with h|h <;> rw [h] <;> decide +kernel
  have pull (u v w : Point Rat) :
      (-χ)*orient (normalize s t u) (normalize s t v) (normalize s t w)= -orient u v w := by
    rw [normalize_orient s t hs hg]
    change (-χ)*(χ*orient u v w)=_
    rcases hχ with h|h <;> rw [h] <;> grind
  obtain ⟨u,v,hin,hout⟩ := hax
  let wa := cornerWeight (a.index u)
  let wb := cornerWeight (a.index v)
  have ma := cornerWeight_mem (a.index u)
  have mb := cornerWeight_mem (a.index v)
  refine ⟨wa,wb,-χ,bary_U3 _ ma,bary_U3 _ mb,FwdB2.admW_U3 4 (by decide) _ ma,
    FwdB2.admW_U3 4 (by decide) _ mb,hsign,?_,?_⟩
  · intro w hw
    obtain ⟨k,rfl⟩ := weight_exhaustive w hw
    apply Or.inl
    rw [dval_orient,carry_weight,carry_weight,carry_weight,ha,ha]
    have hz := hb (b.inverse.index k)
    rw [inverse_index] at hz
    rw [hz,pull]
    exact hout _
  · intro w hw
    obtain ⟨k,rfl⟩ := weight_exhaustive w hw
    rw [dval_orient,carry_weight,carry_weight,carry_weight,ha,ha]
    have hz := ha (a.inverse.index k)
    rw [inverse_index] at hz
    rw [hz,pull]
    have := hin (a.inverse.index k)
    grind

#print axioms axis_certificate
end
end ConvexUnfolding.SectionK.SourcePairs
