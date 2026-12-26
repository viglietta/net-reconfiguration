module

public import ConvexUnfolding.Nets.Obstruction.VertexRays
public import ConvexUnfolding.Nets.Strong.PairClasses

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The vertex-ray test in the actual mesh numbering

The common apex comes from the edge union-find of the supplied mask and
gluing in the given physical development. Corner permutations and the
orientation of each developed face are handled before the four ray tests.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.VertexRays

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.MaskPermutation
open ConvexUnfolding.MaskAdapter ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong

private theorem reorder_ccw (s : Triangle Rat) (k : Fin 3) (hn : Nondegenerate s) :
    ∃ p : Order, p.first=k ∧ Counterclockwise (permute p s) := by
  change orient s.a s.b s.c ≠ 0 at hn
  have hs : 0 < orient s.a s.b s.c ∨ orient s.a s.b s.c < 0 := by grind
  rcases hs with h|h <;> rcases MaskPermutation.fin3_cases k with rfl | rfl | rfl
  · exact ⟨.abc, rfl, h⟩
  · refine ⟨.bca, rfl, ?_⟩
    change 0 < orient s.b s.c s.a
    unfold orient at *; grind
  · refine ⟨.cab, rfl, ?_⟩
    change 0 < orient s.c s.a s.b
    unfold orient at *; grind
  · refine ⟨.acb, rfl, ?_⟩
    change 0 < orient s.a s.c s.b
    unfold orient at *; grind
  · refine ⟨.bac, rfl, ?_⟩
    change 0 < orient s.b s.a s.c
    unfold orient at *; grind
  · refine ⟨.cba, rfl, ?_⟩
    change 0 < orient s.c s.b s.a
    unfold orient at *; grind

/-- The criterion with arbitrary stored corner orders and orientations. -/
theorem markedCorner_contact (s t : Triangle Rat) (g : Fin 3 → Bool) (i j : Fin 3)
    (hg : g i = true) (hcommon : corner s i = corner t j)
    (hns : Nondegenerate s) (hnt : Nondegenerate t) (hw : InteriorsDisjoint s t)
    (hRay : ∀ u v, u ≠ i → v ≠ j → RaysApart (corner s i) (corner s u) (corner t v)) :
    ClosedContact.ContactGlued s t g := by
  obtain ⟨ps, hps, hcs⟩ := reorder_ccw s i hns
  obtain ⟨pt, hpt, hct⟩ := reorder_ccw t j hnt
  have hdis := (disjoint_permute ps pt s t).mpr hw
  apply (Restrict.contact_permute ps pt s t g).mp
  have hmask : (fun k => g (ps.index k)) 0 = true := by change g ps.first=true; rwa [hps]
  have hne (p : Order) : p.second ≠ p.first ∧ p.third ≠ p.first := by cases p <;> decide
  have hs := hne ps
  have ht := hne pt
  rw [hps] at hs
  rw [hpt] at ht
  simp only [permute,hps,hpt,← hcommon] at hcs hct hdis ⊢
  exact contact_of_apart_rays _ _ _ _ _ _ hmask hcs hct hdis
    (hRay _ _ hs.1 ht.1) (hRay _ _ hs.1 ht.2) (hRay _ _ hs.2 ht.1) (hRay _ _ hs.2 ht.2)

/-- Identified corners in mesh coordinates have the same developed point. -/
theorem identified_developed (m : Mesh) (mask : List Bool) (q : Nat → Triangle Rat)
    (hq : MaskGlued m mask q) {u v : Nat × Nat} (hi : MeshGlue.MeshIdentified m mask u v) :
    corner (q u.1) (MeshGlue.fin3 u.2) = corner (q v.1) (MeshGlue.fin3 v.2) := by
  induction hi with
  | refl _ => rfl
  | left ei he hb => simpa only [MeshGlue.fin3_val] using (hq ei he hb).1
  | right ei he hb => simpa only [MeshGlue.fin3_val] using (hq ei he hb).2
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Closed contact for one vertex-glued pair of the actual mask. All geometric
tests are on the four outgoing ray pairs at union-find-identified corners. -/
theorem mesh_vertex_contact (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (q : Nat → Triangle Rat) (hq : MaskGlued m mask q)
    (hd : ∀ f, f < m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hw : PairwiseDisjoint m.faces.length q) (f g : Nat)
    (hf : f < m.faces.length) (hg : g < m.faces.length) (hfg : f ≠ g)
    (hvertex : PairClasses.VertexGlued m mask f g)
    (hRay : ∀ i j : Fin 3, MeshGlue.MeshIdentified m mask (f, i.val) (g, j.val) →
      ∀ u v : Fin 3, u ≠ i → v ≠ j →
        RaysApart (corner (q f) i) (corner (q f) u) (corner (q g) v)) :
    ClosedContact.ContactGlued (q f) (q g) (fun k => MeshGlue.meshGlueB m mask f g k.val) := by
  obtain ⟨i, hi, _⟩ := hvertex.2
  obtain ⟨j, hj, hident⟩ := (GluedPart.meshGlueB_iff m mask hm f g i.val hf hg i.isLt).mp hi
  let k : Fin 3 := ⟨j,hj⟩
  have he := identified_developed m mask q hq hident
  have hc : corner (q f) i = corner (q g) k := by
    change corner (q f) (MeshGlue.fin3 i.val) = corner (q g) (MeshGlue.fin3 k.val) at he
    simpa only [MeshGlue.fin3_val] using he
  exact markedCorner_contact _ _ _ i k hi hc
    (HingeContact.develop_nondegenerate m hm _ f hf (hd f hf))
    (HingeContact.develop_nondegenerate m hm _ g hg (hd g hg))
    (hw f g hf hg hfg) (hRay i k hident)

end ConvexUnfolding.SectionJ.VertexRays

#print axioms ConvexUnfolding.SectionJ.VertexRays.mesh_vertex_contact
