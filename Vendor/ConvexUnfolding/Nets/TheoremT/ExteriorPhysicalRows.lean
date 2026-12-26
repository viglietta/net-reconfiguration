module

public import ConvexUnfolding.Nets.TheoremT.ExteriorForwardRows
public import ConvexUnfolding.Nets.Unfoldings.RowPullback

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Developed exterior rows in S6's counterclockwise record order

A single rigid frame, with determinant sign shared by all faces, identifies
every physical reference corner and every first-order contact row. The two
actual S6 arrays appear directly in the conclusion.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts

open ConvexUnfolding.RationalDevelopmentCertificate
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionC.SourceMassBounds

noncomputable section

theorem sgn_index_inverse (q : Nat → Triangle Rat) (i : Nat) (k : Fin 3) :
    CP.sel (FwdB2.sgnP q i) (CP.sel (FwdB2.sgnP q i) k)=k := by
  unfold FwdB2.sgnP
  split <;> rcases CP.fin3 k with rfl|rfl|rfl <;> rfl

def signedOrder (q : Nat → Triangle Rat) (i : Nat) : Order :=
  if 0<orient (q i).a (q i).b (q i).c then .abc else .acb

theorem signedOrder_index (q : Nat → Triangle Rat) (i : Nat) (k : Fin 3) :
    (signedOrder q i).index k=CP.sel (FwdB2.sgnP q i) k := by
  unfold signedOrder FwdB2.sgnP
  split <;> rcases CP.fin3 k with rfl|rfl|rfl <;> rfl

theorem ordered_corner (q : Nat → Triangle Rat) (i : Nat) (k : Fin 3) :
    corner (CP.pX (FwdB2.sgnP q) q i) (CP.sel (FwdB2.sgnP q i) k)=corner (q i) k := by
  unfold CP.pX FwdB2.sgnP
  split <;> rcases CP.fin3 k with rfl|rfl|rfl <;> rfl

def rowCorner (n : Nat) : Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩

theorem fieldRow_transform (s t : Triangle Rat) (hd : Nondegenerate s) (hg : RootGram s t)
    (A : Nat → Fin 3 → Q2) (f g : Nat) (r : Row) :
    fieldRow (fun i k => pullVector s t (A i k)) f g r=
    (orient t.a t.b t.c/orient s.a s.b s.c)*
      det2 (linearNormalize s t r.2.2) (sub2 (A g (rowCorner r.2.1)) (A f (rowCorner r.1))) := by
  have h := pullVector_det s t hd hg (linearNormalize s t r.2.2)
    (sub (A g (rowCorner r.2.1)) (A f (rowCorner r.1)))
  rw [pullVector_linearNormalize s t hd hg,pullVector_sub] at h
  exact h

theorem forward_physical_rows (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : ConvexUnfolding.SectionJ.Fib.DecodedForward x src e σ β)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (hbound : ConvexUnfolding.SectionJ.Fib.ReferenceBound x (FwdC.fwd (Labels.mesh x) x e σ β) Lay V) :
    let m := FwdC.fwd (Labels.mesh x) x e σ β
    ∃ (o : SectionD.BinarySourceAssembly.Output) (s t : Triangle Rat) (ord : Nat → Order),
      Con.reference coeffHeight x=some o ∧ Nondegenerate s ∧ RootGram s t ∧
      (∀ f, f<1797 → ∀ k : Fin 3, corner (Lay (exteriorTreeFace x m f)) ((ord f).index k)=
        normalize s t (tableCorner (refP o) (srcN x) e f k)) ∧
      let χ := orient t.a t.b t.c/orient s.a s.b s.c
      (χ=1 ∨ χ= -1) ∧ ∀ f g r, IsRow (refP o) (srcN x) e f g r →
        Bounded (χ*det2 (linearNormalize s t r.2.2)
          (sub2 (V (exteriorTreeFace x m g) ((ord g).index (rowCorner r.2.1)))
                (V (exteriorTreeFace x m f) ((ord f).index (rowCorner r.1))))-
          rowValue (refP o) (refH o) nuC circumC (srcN x) e f g r)
          (1984*massBudget (srcT x) (compressionBits (coeffHeight x))) := by
  obtain ⟨o,q,U,href,hq,hU,rfl,rfl⟩ := hbound
  let m := FwdC.fwd (Labels.mesh x) x e σ β
  obtain ⟨ordS,ordE,hS,hE,herr⟩ := forward_row_error x src e σ β hf o href q U hq hU
  obtain ⟨he,hpatch,_⟩ := forward_mask_parts x src e σ β hf
  obtain ⟨hx,hd,hσl,hσt,hβ⟩ := hf
  have hr := Labels.forward_route x src hx e σ β hd hσl hσt hβ
  let s := SourceFlat.face (srcN x) (refP o) 0
  let t := permute (ordS 0) (q (Labels.faceInTree x m 0))
  let fi := exteriorTreeFace x m
  let ord := fun f => Labels.composeOrder (signedOrder q (fi f)) (ordE f)
  have hs : Nondegenerate s := Rat.ne_of_gt
    (SourceFlat.reference_source_positive coeffHeight x src hx o href 0 (by omega))
  have hg : RootGram s t := rootGram_of_corner_metrics t s
    (source_order_metric x src hx m hr o q hq ordS hS 0 (by omega))
  have hplace := exterior_placement x src hx m hr o href q hq hpatch ordS ordE hS hE e he hd
  refine ⟨o,s,t,ord,href,hs,hg,?_,normalize_sign s t hs hg,?_⟩
  · intro f hf k
    simp only [ord,Labels.composeOrder_index,signedOrder_index]
    change corner (CP.pX (FwdB2.sgnP q) q (fi f)) (CP.sel (FwdB2.sgnP q (fi f)) ((ordE f).index k))=_
    rw [ordered_corner,← corner_permute,hplace f hf,corner_map,nominal_corner_table]
  · intro f g r hrow
    have hh := herr f g r hrow
    let A := fun i j => U (fi i) ((ordE i).index j)
    change Bounded (fieldRow (fun i k => pullVector s t (A i k)) f g r-_) _ at hh
    rw [fieldRow_transform s t hs hg] at hh
    simpa only [A,ord,Labels.composeOrder_index,signedOrder_index,CP.pV,fi,m,sgn_index_inverse] using hh

#print axioms forward_physical_rows
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
