module

public import ConvexUnfolding.Nets.Validation.TheoremV

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# H-AREA for the frozen constructor, and Theorem V without an area hypothesis

Module `ConvexUnfolding.Nets.Validation.Areas`.

**What is proved.**
* `inputAreas_con` / `inputAreas_spec`: for every `H` and every valid word,
  `MeshValidationComplete.InputAreas (Con.bodyData H x)`: each supplied doubled area is positive
  and its square is the squared norm of the edge cross product of the triangle at its sorted
  labels in the encoded point list. Ingredients: corner identity by label through the keyed store
  (`readFacet_some`, `Con.vertexE3_of_store`), `IsSpatialArea` from `Con.construct_spec`
  (inherited `compiled_assembly_spatial`, at the scheduled `u = s²`, which lies in the certificate
  domain by `Con.physical_domain`), `ratCode_value`, and permutation invariance (`tri_sortLabel`).
* `theoremV_of_physical_certificate`, `theoremV_of_gap`: `TheoremVSpec (Con.bodyData H)` from a
  hull certificate of the physical body, resp. from a gap certificate of the reference, with
  no area hypothesis left. Both hold for **every** `H` (no use of any particular height value).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.RationalArea ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI.Interface (W)

/-- Squared doubled area of the triangle `PQR` (squared norm of the edge cross product). -/
def tri (P Q R : Q3) : Rat := sq3 (cross3 (sub3 Q P) (sub3 R P))

theorem tri_swap12 (P Q R : Q3) : tri Q P R=tri P Q R := by
  unfold tri sq3 dot3 cross3 sub3; grind

theorem tri_swap23 (P Q R : Q3) : tri P R Q=tri P Q R := by
  unfold tri sq3 dot3 cross3 sub3; grind

theorem sortLabel_cases (a b c : Nat) :
    ((Con.sortLabel (a,b,c)).a=a ∧ (Con.sortLabel (a,b,c)).b=b ∧ (Con.sortLabel (a,b,c)).c=c) ∨
    ((Con.sortLabel (a,b,c)).a=a ∧ (Con.sortLabel (a,b,c)).b=c ∧ (Con.sortLabel (a,b,c)).c=b) ∨
    ((Con.sortLabel (a,b,c)).a=b ∧ (Con.sortLabel (a,b,c)).b=a ∧ (Con.sortLabel (a,b,c)).c=c) ∨
    ((Con.sortLabel (a,b,c)).a=b ∧ (Con.sortLabel (a,b,c)).b=c ∧ (Con.sortLabel (a,b,c)).c=a) ∨
    ((Con.sortLabel (a,b,c)).a=c ∧ (Con.sortLabel (a,b,c)).b=a ∧ (Con.sortLabel (a,b,c)).c=b) ∨
    ((Con.sortLabel (a,b,c)).a=c ∧ (Con.sortLabel (a,b,c)).b=b ∧ (Con.sortLabel (a,b,c)).c=a) := by
  delta Con.sortLabel
  simp only [Nat.min_def,Nat.max_def]
  repeat' split
  all_goals omega

theorem tri_sortLabel (pt : Nat → Q3) (a b c : Nat) :
    tri (pt (Con.sortLabel (a,b,c)).a) (pt (Con.sortLabel (a,b,c)).b) (pt (Con.sortLabel (a,b,c)).c)=
      tri (pt a) (pt b) (pt c) := by
  rcases sortLabel_cases a b c with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ |
      ⟨h1,h2,h3⟩ <;> rw [h1,h2,h3] <;> unfold tri sq3 dot3 cross3 sub3 <;> grind

theorem sortLabel_mem (a b c : Nat) :
    ((Con.sortLabel (a,b,c)).a=a ∨ (Con.sortLabel (a,b,c)).a=b ∨ (Con.sortLabel (a,b,c)).a=c) ∧
    ((Con.sortLabel (a,b,c)).b=a ∨ (Con.sortLabel (a,b,c)).b=b ∨ (Con.sortLabel (a,b,c)).b=c) ∧
    ((Con.sortLabel (a,b,c)).c=a ∨ (Con.sortLabel (a,b,c)).c=b ∨ (Con.sortLabel (a,b,c)).c=c) := by
  rcases sortLabel_cases a b c with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ |
      ⟨h1,h2,h3⟩ <;> omega

theorem physicalPoint_sub (s : Rat) (p q : Q3) :
    SectionB.RationalCircuitIdentities.physicalPoint s (sub3 p q)=
      sub3 (SectionB.RationalCircuitIdentities.physicalPoint s p)
        (SectionB.RationalCircuitIdentities.physicalPoint s q) := by
  unfold SectionB.RationalCircuitIdentities.physicalPoint sub3
  simp only [Q3.mk.injEq,true_and]
  grind

/-- **H-AREA for the frozen constructor (`InputAreas`).** On every valid word the supplied
doubled areas of `Con.bodyData H x` are positive and are the exact spatial areas of the
triangles at their (sorted) labels in the encoded point list. The proof identifies each facet
corner with the keyed store entry of its label (`readFacet`, `Con.vertexE3_of_store`), uses
`Con.construct_spec` (`IsSpatialArea`, from the inherited `compiled_assembly_spatial`) and the
invariance of the area under permuting corners. -/
theorem inputAreas_con (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) : MeshValidationComplete.InputAreas (Con.bodyData H x) := by
  obtain ⟨o,hp,_,_,_,_,_,hread,_,_,_,_,hdom,_,harea⟩ :=
    Con.construct_spec x src hx (SectionB.FiniteSchedule.compressionBits (H x))
      (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))
  have hr : Con.reference H x=some o := hp
  have hsp := Con.physicalBody_spec H x src hx o hr
  have hdomain := Con.physical_domain H x o hr
  intro fc hfc
  unfold Con.bodyData Interface.PhysicalBody.data at hfc
  simp only [List.mem_map] at hfc
  obtain ⟨r,hrm,rfl⟩ := hfc
  have hpos := Con.physical_area_pos H x src hx o hr r hrm
  have hrec : r∈Con.records o (Con.squeezeOf (Con.schedule H x).k) := by
    rw [hsp.2.1] at hrm
    simp only [Con.physicalBodyAt,List.mem_mergeSort] at hrm
    exact hrm
  obtain ⟨q,f,hqz,hf,rfl⟩ := Con.mem_records _ _ r hrec
  obtain ⟨a,b,c⟩ := q
  have hval : (Interface.ratCode (2*SectionC.PointwiseEvaluation.value
      (Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k)
      (SectionC.LiteralBodyCertificate.physicalArea f))).value=
      2*SectionC.PointwiseEvaluation.value
      (Con.squeezeOf (Con.schedule H x).k*Con.squeezeOf (Con.schedule H x).k)
      (SectionC.LiteralBodyCertificate.physicalArea f) := ratCode_value _
  refine ⟨by rw [hval]; exact hpos,?_⟩
  rw [hval]
  refine ⟨by grind,?_⟩
  -- corners of the facet are the store points of its labels
  have hrf := (Con.readFaces_zip _ _ _ hread).2 _ hqz
  obtain ⟨h0,h1,h2,_⟩ := (SectionC.DictionaryAlgebra.readFacet_some _ _ _).mp hrf
  have lt : ∀ v e, (Con.pointStore o (SectionB.FiniteSchedule.compressionBits (H x))).points v=some e →
      v<Con.vertexCount o := by
    intro v e he
    apply Classical.byContradiction
    intro hn
    rw [(hdom v).mpr hn] at he
    cases he
  have la := lt _ _ h0
  have lb := lt _ _ h1
  have lc := lt _ _ h2
  have va := Con.vertexE3_of_store o _ hread a f.p0 h0 la
  have vb := Con.vertexE3_of_store o _ hread b f.p1 h1 lb
  have vc := Con.vertexE3_of_store o _ hread c f.p2 h2 lc
  have hpts : points ((Con.physicalBody H x).data)=
      (List.range (Con.vertexCount o)).map (Con.physicalPoint o (Con.squeezeOf (Con.schedule H x).k)) := by
    rw [points_data,hsp.2.1]; rfl
  have hspat := (harea _ hdomain f hf).2.2.2.1
  obtain ⟨_,hsq⟩ := hspat
  show _=sq3 (cross3 (sub3 (pointAt (points (Con.physicalBody H x).data) (Con.sortLabel (a,b,c)).b)
      (pointAt (points (Con.physicalBody H x).data) (Con.sortLabel (a,b,c)).a))
    (sub3 (pointAt (points (Con.physicalBody H x).data) (Con.sortLabel (a,b,c)).c)
      (pointAt (points (Con.physicalBody H x).data) (Con.sortLabel (a,b,c)).a)))
  have ht := tri_sortLabel (fun v => pointAt (points (Con.physicalBody H x).data) v) a b c
  unfold tri at ht
  rw [ht,hpts,pointAt_map_range _ _ _ la,pointAt_map_range _ _ _ lb,pointAt_map_range _ _ _ lc]
  rw [hsq]
  unfold Con.physicalPoint
  rw [va,vb,vc]
  simp only [SectionC.LiteralStellarBirth.EFacet.value,SectionC.ExprSafety.E3.value,physicalPoint_sub]
  rfl

/-- `InputAreas` holds on every valid word. -/
theorem inputAreas_spec (H : W → Nat) : ∀ x src, BinarySource.parse x=some src →
    MeshValidationComplete.InputAreas (Con.bodyData H x) := inputAreas_con H

/-- **Theorem V from a hull certificate of the physical body** (no area hypothesis). -/
theorem theoremV_of_physical_certificate (H : W → Nat)
    (hcert : ∀ x src, BinarySource.parse x=some src →
      HullCertificate (Con.physicalBody H x).vertices ((Con.physicalBody H x).faces.map Prod.fst)) :
    Interface.TheoremVSpec (Con.bodyData H) :=
  theoremV_of_certificates H hcert (inputAreas_spec H)

/-- **Theorem V from a gap certificate of the reference** (no area hypothesis). -/
theorem theoremV_of_gap (H : W → Nat)
    (hgap : ∀ x src o, BinarySource.parse x=some src → Con.reference H x=some o →
      ∃ δ B : Rat, GapCertificate (refList o) ((Con.physicalBody H x).faces.map Prod.fst) δ ∧
        (∀ v, v<Con.vertexCount o → VBounded (scaleZ (squeezeAt H x) (Con.refPoint o v)) B) ∧
        errAt H x o≤B ∧ 336*errAt H x o*B*B<squeezeAt H x*δ) :
    Interface.TheoremVSpec (Con.bodyData H) :=
  theoremV_of_reference_gap H hgap (inputAreas_spec H)

end ConvexUnfolding.SectionI.Val
