module

public import ConvexUnfolding.Nets.TheoremT.FieldPropagation

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Geometric uniqueness on the actual decoded exterior layout

The inherited footprint and decoder theorems discharge every hinge metric
premise of `propagate_coefficients_unique`. Only actual field gluing and the
root phase remain as the geometric inputs to be transported from the body.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase

open Lean.Grind ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

theorem selected_hinge_geometry (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true)
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈selectedHinges N e (layoutOf P N e)) :
    dot2 (sub2 (lP P N (layoutOf P N e) h.2.2.2) (lP P N (layoutOf P N e) h.2.2.1))
      (sub2 (lP P N (layoutOf P N e) h.2.2.2) (lP P N (layoutOf P N e) h.2.2.1))≠0 ∧
    dot2 (sub2 (capG P H N (layoutOf P N e) h.1) (capG P H N (layoutOf P N e) h.2.1))
      (sub2 (lP P N (layoutOf P N e) h.2.2.2) (lP P N (layoutOf P N e) h.2.2.1))=0 := by
  obtain ⟨⟨i,j,hi,hj,hij,ha,hb⟩,⟨k,l,hk,hl,_,hc,hdd⟩⟩ := hinge_corners P N e hd h hm
  obtain ⟨hf,hg⟩ := selectedHinges_faces N e (layoutOf P N e) h hm
  have hdf := layout_det_ne P N e hP hd h.1 hf
  have hdg := layout_det_ne P N e hP hd h.2.1 hg
  constructor
  · have hs := corner_dot_ne (lP P N (layoutOf P N e)) (lface (layoutOf P N e) h.1) hdf i j hi hj hij
    rw [ha,hb] at hs
    exact hs
  · have hc' := hinge_compatible (lP P N (layoutOf P N e)) (lH H N (layoutOf P N e))
      (lface (layoutOf P N e) h.1) (lface (layoutOf P N e) h.2.1)
      hdf hdg i j k l hi hj hk hl (ha.trans hc.symm) (hb.trans hdd.symm)
    rw [ha,hb] at hc'
    exact hc'

theorem decoded_adj_geometry (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true)
    (f g a b : Nat) (ha : (g,a,b)∈adjOf (selectedHinges N e (layoutOf P N e)) f) :
    dot2 (sub2 (lP P N (layoutOf P N e) b) (lP P N (layoutOf P N e) a))
      (sub2 (lP P N (layoutOf P N e) b) (lP P N (layoutOf P N e) a))≠0 ∧
    dot2 (sub2 (capG P H N (layoutOf P N e) f) (capG P H N (layoutOf P N e) g))
      (sub2 (lP P N (layoutOf P N e) b) (lP P N (layoutOf P N e) a))=0 := by
  obtain ⟨h,hm,hab,hor⟩ := mem_adjOf _ f g a b ha
  have hga := selected_hinge_geometry P H N e hP hd h hm
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  rcases hor with ⟨hf,hg⟩|⟨hf,hg⟩
  · simpa only [hf,hg,h1,h2] using hga
  · simp only [hf,hg,h1,h2] at hga
    refine ⟨hga.1,?_⟩
    have hc := hga.2
    unfold dot2 sub2 at hc ⊢
    grind

theorem x1_coefficients_unique (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (e : List Bool)
    (hP : FootprintAt P N) (hd : decode N e=true)
    (root : Nat) (hr : root<1797) (A : Nat → Rat × Q2) (phi : Rat × Q2)
    (hroot : A root=phi)
    (hglue : ∀ h, h∈selectedHinges N e (layoutOf P N e) →
      fieldAt P H N (layoutOf P N e) h.2.1 (A h.2.1) (lP P N (layoutOf P N e) h.2.2.1)=
        fieldAt P H N (layoutOf P N e) h.1 (A h.1) (lP P N (layoutOf P N e) h.2.2.1) ∧
      fieldAt P H N (layoutOf P N e) h.2.1 (A h.2.1) (lP P N (layoutOf P N e) h.2.2.2)=
        fieldAt P H N (layoutOf P N e) h.1 (A h.1) (lP P N (layoutOf P N e) h.2.2.2))
    (q : Nat) (ff : Rat × Q2)
    (hf : (propagate P H N (layoutOf P N e) (selectedHinges N e (layoutOf P N e)) root).getD q none=some ff) :
    A q=shifted ff phi := by
  apply propagate_coefficients_unique P H N (layoutOf P N e) _ root
    (selectedHinges_faces N e (layoutOf P N e)) hr A phi hroot
    (decoded_adj_geometry P H N e hP hd) ?_ q ff hf
  intro f g a b hadj
  obtain ⟨h,hm,hab,hor⟩ := mem_adjOf _ f g a b hadj
  have hh := hglue h hm
  have h1 := congrArg Prod.fst hab
  have h2 := congrArg Prod.snd hab
  rcases hor with ⟨hff,hgg⟩|⟨hff,hgg⟩
  · simpa only [hff,hgg,h1,h2] using hh
  · simp only [hff,hgg,h1,h2] at hh
    exact ⟨hh.1.symm,hh.2.symm⟩

#print axioms decoded_adj_geometry
#print axioms x1_coefficients_unique
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase
