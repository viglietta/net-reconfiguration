module

public import ConvexUnfolding.Nets.TheoremT.Body7
public import ConvexUnfolding.Nets.Unfoldings.CandidateSoundness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A reference development from its actual planar metric
This module constructs an opposite-sided development of a nondegenerate planar
reference tree. Its root is centered and aligned with a supplied body root.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT

def flatMetric (r : Triangle Rat) : MetricData :=
  ⟨sq (sub r.b r.a), dot (sub r.b r.a) (sub r.c r.a), sq (sub r.c r.a),
    (orient r.a r.b r.c).abs⟩

def centered (r : Triangle Rat) : Triangle Rat := ⟨(0,0), sub r.b r.a, sub r.c r.a⟩

theorem flatMetric_valid (r : Triangle Rat) (hn : Nondegenerate r) : ValidMetric (flatMetric r) := by
  have hd : det (sub r.b r.a) (sub r.c r.a)≠0 := hn
  have hs := sq_pos_of_det_ne _ _ hd
  have hl := lagrange (sub r.b r.a) (sub r.c r.a)
  have ha := abs_mul_self' (orient r.a r.b r.c)
  unfold ValidMetric flatMetric
  refine ⟨by grind, ?_⟩
  change (orient r.a r.b r.c).abs*(orient r.a r.b r.c).abs = _
  rw [ha]
  change det (sub r.b r.a) (sub r.c r.a)*det (sub r.b r.a) (sub r.c r.a) = _
  grind

theorem flatMetric_delta_ne (r : Triangle Rat) (hn : Nondegenerate r) : (flatMetric r).delta≠0 := by
  change (orient r.a r.b r.c).abs≠0
  intro hz
  have ha := abs_mul_self' (orient r.a r.b r.c)
  rw [hz] at ha
  have he : orient r.a r.b r.c=0 := by grind
  exact hn he

theorem realizes_flat_edges (q r : Triangle Rat) (h : Realizes q (flatMetric r)) (k l : Fin 3) :
    sq (sub (corner q k) (corner q l))=sq (sub (corner r k) (corner r l)) := by
  obtain ⟨hs,hp,ht⟩ := h
  simp only [flatMetric, embed_self] at hs hp ht
  have hk : k=0 ∨ k=1 ∨ k=2 := by omega
  have hl : l=0 ∨ l=1 ∨ l=2 := by omega
  rcases hk with rfl|rfl|rfl <;> rcases hl with rfl|rfl|rfl <;>
    simp [corner] <;> unfold sq dot sub at * <;> grind

theorem centered_realizes (r : Triangle Rat) : Realizes (centered r) (flatMetric r) := by
  unfold Realizes centered flatMetric
  simp only [embed_self]
  unfold sub sq dot
  grind

theorem centered_orient (r : Triangle Rat) :
    orient (centered r).a (centered r).b (centered r).c=orient r.a r.b r.c := by
  unfold centered orient sub
  grind

theorem realizes_mirror_flat (q r : Triangle Rat) (h : Realizes q (flatMetric r)) :
    Realizes (mapTriangle mirrorPt q) (flatMetric r) := by
  obtain ⟨hs,hp,ht⟩ := h
  refine ⟨?_,?_,?_⟩
  · change sq (sub (mirrorPt q.b) (mirrorPt q.a))=_
    rw [sq_sub_mirror]
    exact hs
  · change dot (sub (mirrorPt q.b) (mirrorPt q.a)) (sub (mirrorPt q.c) (mirrorPt q.a))=_
    have he : dot (sub (mirrorPt q.b) (mirrorPt q.a)) (sub (mirrorPt q.c) (mirrorPt q.a))=
        dot (sub q.b q.a) (sub q.c q.a) := by unfold dot sub mirrorPt; grind
    rw [he]
    exact hp
  · change sq (sub (mirrorPt q.c) (mirrorPt q.a))=_
    rw [sq_sub_mirror]
    exact ht

theorem aligned_root_exists (r b : Triangle Rat) (hr : Nondegenerate r) (hb : Nondegenerate b) :
    ∃ q : Triangle Rat, q.a=(0,0) ∧ Realizes q (flatMetric r) ∧
      (0<orient q.a q.b q.c ↔ 0<orient b.a b.b b.c) := by
  by_cases he : 0<orient r.a r.b r.c ↔ 0<orient b.a b.b b.c
  · exact ⟨centered r, rfl, centered_realizes r, by rw [centered_orient]; exact he⟩
  · refine ⟨mapTriangle mirrorPt (centered r), ?_, realizes_mirror_flat _ _ (centered_realizes r), ?_⟩
    · change ((0:Rat),-(0:Rat))=(0,0)
      apply Prod.ext <;> simp only <;> grind
    · change (0<orient (mirrorPt (centered r).a) (mirrorPt (centered r).b) (mirrorPt (centered r).c)) ↔ _
      rw [orient_mirror, centered_orient]
      unfold Nondegenerate at hr hb
      grind

theorem hinge_orient_same_sign (q r : Triangle Rat) (l t : Fin 3)
    (h : 0<orient q.a q.b q.c ↔ 0<orient r.a r.b r.c)
    (hq : Nondegenerate q) (hr : Nondegenerate r) :
    (0<orient (corner q l) (corner q t) (corner q (remaining l t))) ↔
      (0<orient (corner r l) (corner r t) (corner r (remaining l t))) := by
  have hl : l=0 ∨ l=1 ∨ l=2 := by omega
  have ht : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases hl with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;>
    simp [remaining, corner] <;> unfold Nondegenerate orient at * <;> grind

theorem tree_orient_same_sign (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (q r : Nat → Triangle Rat)
    (hq : TreeGlued F parent left right q) (hr : TreeGlued F parent left right r)
    (hoq : HingeOpposite F parent left right q) (hor : HingeOpposite F parent left right r)
    (hnq : ∀ i, i<F → Nondegenerate (q i)) (hnr : ∀ i, i<F → Nondegenerate (r i))
    (h0 : 0<orient (q 0).a (q 0).b (q 0).c ↔ 0<orient (r 0).a (r 0).b (r 0).c) :
    ∀ i, i<F → (0<orient (q i).a (q i).b (q i).c ↔ 0<orient (r i).a (r i).b (r i).c) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hz : i=0
    · subst i
      exact h0
    · have hi0 : 0<i := by omega
      obtain ⟨hp,ha,hb⟩ := hq i hi0 hi
      obtain ⟨_,hc,hd⟩ := hr i hi0 hi
      have hpF : parent i<F := by omega
      have hs := hinge_orient_same_sign (q (parent i)) (r (parent i)) (left i) (right i)
        (ih (parent i) hp hpF) (hnq _ hpF) (hnr _ hpF)
      have hqo := hoq i hi0 hi
      have hro := hor i hi0 hi
      unfold Opposite at hqo hro
      rw [← ha, ← hb, ← hc, ← hd] at hs
      grind

/-- A raw reference development with exact metrics, centered root and aligned orientation. -/
theorem reference_development (F : Nat) (parent : Nat → Nat) (left right : Nat → Fin 3)
    (P Bod : Nat → Triangle Rat) (hF : 0<F)
    (hP : TreeGlued F parent left right P) (he : ∀ i, 0<i → i<F → left i≠right i)
    (hnP : ∀ i, i<F → Nondegenerate (P i))
    (hB : TreeGlued F parent left right Bod) (hoB : HingeOpposite F parent left right Bod)
    (hnB : ∀ i, i<F → Nondegenerate (Bod i)) :
    ∃ Lay : Nat → Triangle Rat,
      TreeGlued F parent left right Lay ∧
      (∀ i, i<F → Realizes (Lay i) (flatMetric (P i))) ∧
      HingeOpposite F parent left right Lay ∧ (Lay 0).a=(0,0) ∧
      (∀ i, i<F → Nondegenerate (Lay i)) ∧
      (∀ i, i<F → (0<orient (Lay i).a (Lay i).b (Lay i).c ↔
        0<orient (Bod i).a (Bod i).b (Bod i).c)) := by
  obtain ⟨root, hroot0, hroot, hsign⟩ := aligned_root_exists (P 0) (Bod 0) (hnP 0 hF) (hnB 0 hF)
  have hv : ∀ i, i<F → ValidMetric (flatMetric (P i)) := fun i hi => flatMetric_valid _ (hnP i hi)
  have hd : ∀ i, i<F → (flatMetric (P i)).delta≠0 := fun i hi => flatMetric_delta_ne _ (hnP i hi)
  have hs : ∀ i, 0<i → i<F → ∀ q : Triangle Rat,
      Realizes q (flatMetric (P (parent i))) →
      sq (sub (corner q (right i)) (corner q (left i)))=(flatMetric (P i)).s := by
    intro i hi0 hi q hq
    have hc := realizes_flat_edges q (P (parent i)) hq (right i) (left i)
    obtain ⟨_,ha,hb⟩ := hP i hi0 hi
    change _=sq (sub (P i).b (P i).a)
    rw [ha,hb]
    exact hc
  let Lay := canonicalLayout F root parent left right (fun i => flatMetric (P i))
  obtain ⟨ht,hm,ho⟩ := Development.canonicalLayout_sound F root parent left right (fun i => flatMetric (P i))
    hroot (fun i h0 hi => (hP i h0 hi).1) he hv hd hs
  have hnd : ∀ i, i<F → Nondegenerate (Lay i) := fun i hi =>
    metric_nondegenerate _ _ (hv i hi) (hd i hi) (hm i hi)
  have hzero : Lay 0=root := Development.canonicalPrefix_root _ _ _ _ _ _
  refine ⟨Lay,ht,hm,ho,?_,hnd,?_⟩
  · rw [hzero]
    exact hroot0
  · exact tree_orient_same_sign F parent left right Lay Bod ht hB ho hoB hnd hnB (by rw [hzero]; exact hsign)

#print axioms reference_development
end ConvexUnfolding.SectionJ.TheoremT
