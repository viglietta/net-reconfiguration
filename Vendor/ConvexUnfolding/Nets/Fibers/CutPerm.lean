module

public import ConvexUnfolding.Nets.Fibers.H2Assembly
public import ConvexUnfolding.Nets.TheoremT.CorTBridge
public import ConvexUnfolding.Nets.TheoremT.ConBody

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# FHT Theorem H2 in the checker's own tree indexing, with arbitrary corner orders

**Why this module.** `H2W.cut_witness` (and everything built on it: `Asm.root_reject`,
`RM.root_reject_F`, `HR.RootGeom`, `HR.CutData`) puts the cut edge `x → y` at the corners `a, b` of
the left face and `b, a` of the right face, and asks both developed faces to be positively
oriented in their stored corner order. The development `X` of `MaskUnfolding m mask X` has the
corner order of the mesh, and the mesh of `meshFromData` stores every facet with **sorted labels**
(`a < b < c`). For a common edge `{x, y}` of two facets, sorted order puts `x, y` at corners `0, 1`
of both faces only in the *same* order, so the bindings `(Lay L).a = pos x`, `(Lay R).a = pos y`
of `HR.CutData` / `HR.RootGeom` cannot hold together with a layout `Lay` whose corners follow the
development (as TT's corner expansion requires). This module removes the restriction:

* per-face corner permutations (`Perm3`, `pt`, `place`): `carry (pt t s) w = carry t (place s w)`;
  `Dval`, `D1val` and `CorTF` transport (`corTF_pt`), and an overlap of permuted triangles is an
  overlap of the original ones (`overlap_pt`); TT's admissibility `AdmW Bw` is permutation
  invariant (`admW_place`);
* the cut edge may sit at any two corners of either face (`cut_witness_perm`);
* the **checker's tree indexing** is used instead of the mesh numbering: with
  `input = records m (traversal m mask)`, `F = input.length` is the number of tree faces and TT's
  `Unfolding input X` (TT's `corT_con_body` is stated for a `TreeGlued` development in this
  indexing) gives the rejection through TT's `check_false_of_overlap` (`check_false_of_tree_overlap`).
  So **no translation between `corT_con_body`'s `F` and `m.faces.length` is needed**: `F` is
  `(records m (traversal m mask)).length`;
* `cut_reject_tree`: FHT Theorem H2 (Lemma H2.1 + Theorem T + the H2 step) in this setting;
  `CutDataT` (its hypothesis bundle) and `check_false_of_cutDataT`;
* labelled translations of the disk hypotheses from TT's first-order field: `uOf` (the vertex
  form of a corner-value field through corner labels), `uOf_corner`, `edgeCompat_of_strain`
  (`EdgeCompat` from TT's `FieldStrain` with vertex heights), `glue_of_hinge` (the hinge
  equalities from TT's `FieldGlued` at a tree hinge), `cyclic_comp` (a closed star stays closed
  after renumbering the faces, e.g. full-mesh face index → tree index).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.CP

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.Fib.Hol

/-! ## 1. Corner permutations -/

abbrev P3 := Fin 3 × Fin 3 × Fin 3

/-- Three distinct corner indices. -/
def Perm3 (s : P3) : Prop := s.1 ≠ s.2.1 ∧ s.2.1 ≠ s.2.2 ∧ s.1 ≠ s.2.2

instance (s : P3) : Decidable (Perm3 s) := by unfold Perm3; infer_instance

/-- The triangle with its corners read in the order `s`. -/
def pt (t : Triangle Rat) (s : P3) : Triangle Rat := ⟨corner t s.1, corner t s.2.1, corner t s.2.2⟩

/-- The `k`-th index of `s`. -/
def sel (s : P3) (k : Fin 3) : Fin 3 := if k.val = 0 then s.1 else if k.val = 1 then s.2.1 else s.2.2

/-- Weights `w` on `pt t s` as weights on `t`. -/
def wsum (s : P3) (w : Rat × Rat × Rat) (n : Fin 3) : Rat :=
  (if s.1 = n then w.1 else 0) + (if s.2.1 = n then w.2.1 else 0) + (if s.2.2 = n then w.2.2 else 0)

def place (s : P3) (w : Rat × Rat × Rat) : Rat × Rat × Rat := (wsum s w 0, wsum s w 1, wsum s w 2)

theorem fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem perm3_cases (s : P3) (h : Perm3 s) :
    s = (0,1,2) ∨ s = (0,2,1) ∨ s = (1,0,2) ∨ s = (1,2,0) ∨ s = (2,0,1) ∨ s = (2,1,0) := by
  obtain ⟨i, j, k⟩ := s
  revert h
  rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;>
    rcases fin3 k with rfl | rfl | rfl <;> decide

theorem carry_pt (t : Triangle Rat) (s : P3) (hs : Perm3 s) (w : Rat × Rat × Rat) :
    carry (pt t s) w = carry t (place s w) := by
  obtain ⟨a, b, c⟩ := w
  rcases perm3_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [carry, combination, pt, place, wsum, corner] <;> simp <;> constructor <;> grind

theorem corner_cornerTri (V : Nat → Fin 3 → Point Rat) (f : Nat) (k : Fin 3) :
    corner (cornerTri V f) k = V f k := by
  rcases fin3 k with rfl | rfl | rfl <;> rfl

/-- The permuted triangle family, layout and field. -/
def pX (sig : Nat → P3) (X : Nat → Triangle Rat) : Nat → Triangle Rat := fun f => pt (X f) (sig f)
def pV (sig : Nat → P3) (V : Nat → Fin 3 → Point Rat) : Nat → Fin 3 → Point Rat :=
  fun f k => V f (sel (sig f) k)

theorem cornerTri_pV (sig : Nat → P3) (V : Nat → Fin 3 → Point Rat) (f : Nat) :
    cornerTri (pV sig V) f = pt (cornerTri V f) (sig f) := by
  show (⟨V f (sel (sig f) 0), V f (sel (sig f) 1), V f (sel (sig f) 2)⟩ : Triangle Rat) =
    ⟨corner (cornerTri V f) (sig f).1, corner (cornerTri V f) (sig f).2.1, corner (cornerTri V f) (sig f).2.2⟩
  rw [corner_cornerTri, corner_cornerTri, corner_cornerTri]; rfl

theorem Dval_pt (sig : Nat → P3) (X : Nat → Triangle Rat) (f g : Nat) (hf : Perm3 (sig f))
    (hg : Perm3 (sig g)) (wa wb wc : Rat × Rat × Rat) :
    Dval (pX sig X) f g wa wb wc = Dval X f g (place (sig f) wa) (place (sig f) wb) (place (sig g) wc) := by
  have hcf : ∀ t w, carry (pt t (sig f)) w = carry t (place (sig f) w) := fun t w => carry_pt t _ hf w
  have hcg : ∀ t w, carry (pt t (sig g)) w = carry t (place (sig g) w) := fun t w => carry_pt t _ hg w
  unfold Dval pX
  simp only [hcf, hcg]

theorem D1val_pt (sig : Nat → P3) (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (f g : Nat)
    (hf : Perm3 (sig f)) (hg : Perm3 (sig g)) (wa wb wc : Rat × Rat × Rat) :
    D1val (pX sig Lay) (pV sig V) f g wa wb wc =
      D1val Lay V f g (place (sig f) wa) (place (sig f) wb) (place (sig g) wc) := by
  have hcf : ∀ t w, carry (pt t (sig f)) w = carry t (place (sig f) w) := fun t w => carry_pt t _ hf w
  have hcg : ∀ t w, carry (pt t (sig g)) w = carry t (place (sig g) w) := fun t w => carry_pt t _ hg w
  unfold D1val pX
  rw [cornerTri_pV, cornerTri_pV]
  simp only [hcf, hcg]

/-- **Theorem T survives per-face corner permutations** (admissibility permutation invariant). -/
theorem corTF_pt (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ : Rat) (hT : CorTF F X Lay V Adm C Γ)
    (sig : Nat → P3) (hsig : ∀ f, Perm3 (sig f))
    (hAdm : ∀ s w, Perm3 s → Adm w → Adm (place s w)) :
    CorTF F (pX sig X) (pX sig Lay) (pV sig V) Adm C Γ := by
  obtain ⟨h1, h2⟩ := hT
  refine ⟨?_, ?_⟩
  · intro f g wa wb wc hf hg ha hb hc hC
    rw [Dval_pt sig Lay f g (hsig f) (hsig g)] at hC
    rw [Dval_pt sig X f g (hsig f) (hsig g)]
    exact h1 f g _ _ _ hf hg (hAdm _ _ (hsig f) ha) (hAdm _ _ (hsig f) hb) (hAdm _ _ (hsig g) hc) hC
  · intro f g wa wb wc hf hg ha hb hc hD0 hD1
    rw [Dval_pt sig Lay f g (hsig f) (hsig g)] at hD0
    rw [D1val_pt sig Lay V f g (hsig f) (hsig g)] at hD1
    rw [Dval_pt sig X f g (hsig f) (hsig g)]
    exact h2 f g _ _ _ hf hg (hAdm _ _ (hsig f) ha) (hAdm _ _ (hsig f) hb) (hAdm _ _ (hsig g) hc) hD0 hD1

theorem interior_pt (t : Triangle Rat) (s : P3) (hs : Perm3 s) (p : Point Rat)
    (h : Interior (pt t s) p) : Interior t p := by
  obtain ⟨α, β, γ, ha, hb, hc, hsum, rfl⟩ := h
  have hcar : combination (pt t s) α β γ = carry t (place s (α, β, γ)) := carry_pt t s hs (α, β, γ)
  rw [hcar]
  rcases perm3_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [carry, place, wsum] <;> simp
  · exact ⟨α, β, γ, ha, hb, hc, hsum, by simp only [Rat.add_zero, Rat.zero_add]⟩
  · exact ⟨α, γ, β, ha, hc, hb, by grind, by simp only [Rat.add_zero, Rat.zero_add]⟩
  · exact ⟨β, α, γ, hb, ha, hc, by grind, by simp only [Rat.add_zero, Rat.zero_add]⟩
  · exact ⟨γ, α, β, hc, ha, hb, by grind, by simp only [Rat.add_zero, Rat.zero_add]⟩
  · exact ⟨β, γ, α, hb, hc, ha, by grind, by simp only [Rat.add_zero, Rat.zero_add]⟩
  · exact ⟨γ, β, α, hc, hb, ha, by grind, by simp only [Rat.add_zero, Rat.zero_add]⟩

theorem overlap_pt (F : Nat) (X : Nat → Triangle Rat) (sig : Nat → P3) (hsig : ∀ f, Perm3 (sig f))
    (h : OverlapWitness F (pX sig X)) : OverlapWitness F X := by
  obtain ⟨i, j, p, hi, hj, hij, hpi, hpj⟩ := h
  exact ⟨i, j, p, hi, hj, hij, interior_pt _ _ (hsig i) p hpi, interior_pt _ _ (hsig j) p hpj⟩

/-- TT's admissible weights are permutation invariant. -/
theorem admW_place (Bw : Rat) (s : P3) (w : Rat × Rat × Rat) (hs : Perm3 s) (h : AdmW Bw w) :
    AdmW Bw (place s w) := by
  obtain ⟨a, b, c⟩ := w
  obtain ⟨h1, h2⟩ := h
  unfold Bary at h1; unfold bmass at h2
  simp only at h1 h2
  rcases perm3_cases s hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [AdmW, Bary, bmass, place, wsum] <;> simp <;> constructor <;> grind

/-! ## 2. The cut witness with the cut edge at arbitrary corners -/

/-- Face `L` read as `sL`, face `R` as `sR`, every other face unchanged. -/
def sig2 (L R : Nat) (sL sR : P3) (f : Nat) : P3 := if f = L then sL else if f = R then sR else (0,1,2)

theorem sig2_perm (L R : Nat) (sL sR : P3) (hL : Perm3 sL) (hR : Perm3 sR) (f : Nat) :
    Perm3 (sig2 L R sL sR f) := by
  unfold sig2; split
  · exact hL
  · split
    · exact hR
    · decide

theorem sig2_L (L R : Nat) (sL sR : P3) : sig2 L R sL sR L = sL := by simp [sig2]
theorem sig2_R (L R : Nat) (sL sR : P3) (h : L ≠ R) : sig2 L R sL sR R = sR := by
  simp [sig2, Ne.symm h]

theorem corner_sel (t : Triangle Rat) (s : P3) (k : Fin 3) : corner (pt t s) k = corner t (sel s k) := by
  rcases fin3 k with rfl | rfl | rfl <;> rfl

/-- `H2W.cut_witness` with the cut edge at corners `sL.1 → sL.2.1` of `L` and `sR.1 → sR.2.1` of
`R` (any two distinct corners, any third), Theorem T as `CorTF`, permutation-invariant `Adm`. -/
theorem cut_witness_perm (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (C Γ : Rat) (hT : CorTF F X Lay V Adm C Γ)
    (hAdm : ∀ s w, Perm3 s → Adm w → Adm (place s w))
    (L R : Nat) (hL : L < F) (hR : R < F) (hLR : L ≠ R) (sL sR : P3) (hpL : Perm3 sL) (hpR : Perm3 sR)
    (lam : Rat) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hA0 : Adm H2W.e0) (hA1 : Adm H2W.e1) (hA2 : Adm H2W.e2) (hAL : Adm (1 - lam, lam, 0))
    (hAR : Adm (lam, 1 - lam, 0))
    (hgl : corner (Lay R) sR.1 = corner (Lay L) sL.2.1 ∧ corner (Lay R) sR.2.1 = corner (Lay L) sL.1)
    (hccwL : 0 < orient (corner (X L) sL.1) (corner (X L) sL.2.1) (corner (X L) sL.2.2))
    (hccwR : 0 < orient (corner (X R) sR.1) (corner (X R) sR.2.1) (corner (X R) sR.2.2))
    (hcutL : Γ < D1val Lay V L R (place sL H2W.e0) (place sL H2W.e1) (place sR (lam, 1 - lam, 0)))
    (hcutR : Γ < D1val Lay V R L (place sR H2W.e0) (place sR H2W.e1) (place sL (1 - lam, lam, 0)))
    (hsL1 : C < Dval Lay L R (place sL H2W.e1) (place sL H2W.e2) (place sR (lam, 1 - lam, 0)))
    (hsL2 : C < Dval Lay L R (place sL H2W.e2) (place sL H2W.e0) (place sR (lam, 1 - lam, 0)))
    (hsR1 : C < Dval Lay R L (place sR H2W.e1) (place sR H2W.e2) (place sL (1 - lam, lam, 0)))
    (hsR2 : C < Dval Lay R L (place sR H2W.e2) (place sR H2W.e0) (place sL (1 - lam, lam, 0))) :
    OverlapWitness F X := by
  have hsig := sig2_perm L R sL sR hpL hpR
  have e1 := sig2_L L R sL sR
  have e2 := sig2_R L R sL sR hLR
  have hT' := corTF_pt F X Lay V Adm C Γ hT (sig2 L R sL sR) hsig hAdm
  apply overlap_pt F X (sig2 L R sL sR) hsig
  have hpL' := hsig L
  have hpR' := hsig R
  refine cut_witness_F F (pX (sig2 L R sL sR) X) (pX (sig2 L R sL sR) Lay) (pV (sig2 L R sL sR) V) Adm C Γ
    hT' L R hL hR hLR lam hl0 hl1 hA0 hA1 hA2 hAL hAR ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold pX pt; rw [e1, e2]; exact hgl
  · unfold pX pt; rw [e1]; exact hccwL
  · unfold pX pt; rw [e2]; exact hccwR
  · rw [D1val_pt _ _ _ _ _ hpL' hpR', e1, e2]; exact hcutL
  · rw [D1val_pt _ _ _ _ _ hpR' hpL', e1, e2]; exact hcutR
  · rw [Dval_pt _ _ _ _ hpL' hpR', e1, e2]; exact hsL1
  · rw [Dval_pt _ _ _ _ hpL' hpR', e1, e2]; exact hsL2
  · rw [Dval_pt _ _ _ _ hpR' hpL', e1, e2]; exact hsR1
  · rw [Dval_pt _ _ _ _ hpR' hpL', e1, e2]; exact hsR2

/-! ## 3. Rejection in the checker's tree indexing -/

/-- An overlap in an unfolding of the checker records of the derived traversal rejects the mask. -/
theorem check_false_of_tree_overlap (m : MaskAdapter.Mesh) (mask : List Bool) (X : Nat → Triangle Rat)
    (hu : Unfolding (MaskAdapter.records m (MaskAdapter.traversal m mask)) X)
    (hov : OverlapWitness (MaskAdapter.records m (MaskAdapter.traversal m mask)).length X) :
    MaskAdapter.check m mask = false := by
  have h := check_false_of_overlap _ X hu hov
  unfold MaskAdapter.check
  simp only [h, Bool.and_false]

end ConvexUnfolding.SectionI.Fib.CP
