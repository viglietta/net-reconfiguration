module

public import ConvexUnfolding.Nets.Canonical.X1FlatCand0
public import ConvexUnfolding.Nets.Canonical.X1FlatCand1
public import ConvexUnfolding.Nets.Canonical.X1FlatCand2
public import ConvexUnfolding.Nets.Canonical.X1FlatCand3
public import ConvexUnfolding.Nets.Canonical.X1FlatCand4
public import ConvexUnfolding.Nets.Canonical.X1FlatCand5
public import ConvexUnfolding.Nets.Canonical.X1FlatCand6
public import ConvexUnfolding.Nets.Canonical.X1FlatCand7
public import ConvexUnfolding.Nets.Canonical.X1FlatCand8
public import ConvexUnfolding.Nets.Canonical.X1FlatCand9
public import ConvexUnfolding.Nets.Canonical.X1FlatCand10
public import ConvexUnfolding.Nets.Canonical.X1FlatCand11
public import ConvexUnfolding.Nets.Canonical.X1FlatCand12
public import ConvexUnfolding.Nets.Canonical.X1FlatCand13
public import ConvexUnfolding.Nets.Canonical.X1FlatCand14
public import ConvexUnfolding.Nets.Canonical.X1FlatCand15
public import ConvexUnfolding.Nets.Canonical.X1FlatCand16
public import ConvexUnfolding.Nets.Canonical.X1FlatCand17
public import ConvexUnfolding.Nets.Canonical.X1FlatCand18
public import ConvexUnfolding.Nets.Canonical.X1FlatCand19
public import ConvexUnfolding.Nets.Canonical.X1FlatCand20
public import ConvexUnfolding.Nets.Canonical.X1FlatCand21
public import ConvexUnfolding.Nets.Canonical.X1Relabel
public import ConvexUnfolding.Nets.Canonical.Canonical

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Proposition C, items (b)/(c): the flat classification of the recorded `e0` layout

The recorded flat layout of the canonical exterior `e0` (`X1FlatData`: 1564 points, 1797 faces,
the 49 faces of assembly B) has 1748 · 49 = 85,652 cross pairs (A face first, as in `x1Of`).

Proved here (kernel checks plus short proofs; no hypotheses):

* `cand_ok` (kernel checks in `X1FlatCand0..21`): every one of the 1,853 candidate pairs (A face
  whose bounding box is not strictly separated from the B face's) is classified by EXT's
  `classifyPair` exactly as listed;
* `SepCore` (**separation core**, a closed Boolean fact taken as a hypothesis): every other cross
  pair (83,799) has a strict bounding-box gap, so `classifyPair = .disjoint` by `sepB_disjoint`.
  It evaluates to `true` by compiled `#eval` and in the exact Python generator; its kernel check
  needs more than 3.7 GB even for one B face (snapshots `failed/scratch_mem_flatsep*`), beyond the
  shared machine;
* `contact_counts`: the listed candidates are 778 disjoint pairs, 1,065 shared points and 10
  shared edges, with 3,094 rows in total;
* **`flat_classify`** (given `SepCore`): for every A face `f` and every B face `g`, `classifyPair (triL f) (triL g)`
  is the listed contact (`expectFG`), in particular never `.overlap` or `.unexpected`;
* `orient_ok`: every recorded layout triangle is positively oriented;
* **`final_of_contacts`**: the last conjunct of `x1Core` on the recorded triangles holds as soon as
  every listed contact is accepted at first order (`acceptFirstOrder`) by the row values;
* **`x1Core_e0`**: `x1Core triL field value hinge 1 e0 = true` from: `SepCore`, the three-tree facts of `e0`
  (`PartsE0`), the field being defined on every face, `hinge = true`, and the row signs of the 1,075
  listed contacts.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind

/-- All candidate pairs `(g, f, kind, rows)` (1,853). -/
def candFlat : List (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)) :=
  candK0++candK1++candK2++candK3++candK4++candK5++candK6++candK7++candK8++candK9++candK10++candK11++candK12++candK13++candK14++candK21++candK15++candK16++candK17++candK18++candK19++candK20

theorem cand_ok : candFlat.all candCheck1=true := by
  unfold candFlat
  simp only [List.all_append, cand_ok0, cand_ok1, cand_ok2, cand_ok3, cand_ok4, cand_ok5, cand_ok6, cand_ok7, cand_ok8, cand_ok9, cand_ok10, cand_ok11, cand_ok12, cand_ok13, cand_ok14, cand_ok15, cand_ok16, cand_ok17, cand_ok18, cand_ok19, cand_ok20, cand_ok21, Bool.and_self]

theorem candG_keys : candG.map Prod.fst=bList := by decide +kernel

/-- The candidate pairs of `candG` are exactly the pairs of `candFlat`, in order. -/
theorem cover_ok : candG.flatMap (fun gf => gf.2.map (fun f => (gf.1, f)))=candFlat.map (fun c => (c.1, c.2.1)) := by
  decide +kernel

/-- Every non-candidate A face of `g` has a strict box gap with `g`. -/
def sepCheck (g : Nat) (cs : List Nat) : Bool :=
  (List.range 1797).all (fun f => bList.contains f || cs.contains f || sepB (triL f) (triL g))

/-- **Separation core, as a closed Boolean fact**: every non-candidate cross pair has a strict
bounding-box gap (85,652 pairs). Verified by compiled evaluation and by the exact Python generator;
its kernel check exceeds the shared machine's memory (see the module docstring). -/
def SepCore : Prop := candG.all (fun gf => sepCheck gf.1 gf.2)=true


theorem contact_counts :
    (candFlat.filter (fun c => c.2.2.1==0)).length=778 ∧ (candFlat.filter (fun c => c.2.2.1==1)).length=1065 ∧
    (candFlat.filter (fun c => c.2.2.1==2)).length=10 ∧ (candFlat.flatMap (fun c => c.2.2.2)).length=3094 := by
  decide +kernel

/-- The listed contact of the cross pair `(f, g)`. -/
def expectFG (f g : Nat) : Contact :=
  match candFlat.find? (fun c => c.1==g && c.2.1==f) with
  | some c => expectC (triL f) (triL g) c.2.2.1 c.2.2.2
  | none => .disjoint

theorem find_spec (f g : Nat) (c : (Nat × Nat × Nat × List (Nat × Nat × Nat × Nat × Bool)))
    (h : candFlat.find? (fun c => c.1==g && c.2.1==f)=some c) : c∈candFlat ∧ c.1=g ∧ c.2.1=f := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this

/-- **The flat classification of `e0`**: every cross pair is classified as listed. -/
theorem flat_classify (hsep : SepCore) (g : Nat) (hg : bList.contains g=true) (f : Nat) (hf : f<1797) (hfB : bList.contains f=false) :
    classifyPair (triL f) (triL g)=expectFG f g := by
  unfold expectFG
  cases hfd : candFlat.find? (fun c => c.1==g && c.2.1==f) with
  | some c =>
    obtain ⟨hc, hcg, hcf⟩ := find_spec f g c hfd
    subst hcg; subst hcf
    exact candCheck1_spec candFlat cand_ok c hc
  | none =>
    rw [List.contains_iff_mem, ← candG_keys] at hg
    obtain ⟨⟨g', fs⟩, hm, hg'⟩ := List.mem_map.mp hg
    simp only [] at hg'
    subst hg'
    have hnot : fs.contains f=false := by
      apply Bool.eq_false_iff.mpr
      intro hc
      have hmem : (g', f)∈candG.flatMap (fun gf => gf.2.map (fun f => (gf.1, f))) :=
        List.mem_flatMap.mpr ⟨(g', fs), hm, List.mem_map.mpr ⟨f, List.contains_iff_mem.mp hc, rfl⟩⟩
      rw [cover_ok] at hmem
      obtain ⟨c, hc', hcc⟩ := List.mem_map.mp hmem
      rw [List.find?_eq_none] at hfd
      apply hfd c hc'
      simp only [Prod.mk.injEq] at hcc
      simp [hcc.1, hcc.2]
    have hs := List.all_eq_true.mp hsep (g', fs) hm
    unfold sepCheck at hs
    have h := List.all_eq_true.mp hs f (List.mem_range.mpr hf)
    simp only [] at h
    rw [hfB, hnot, Bool.false_or, Bool.false_or] at h
    exact sepB_disjoint _ _ h

/-- Every recorded layout triangle is positively oriented. -/
theorem orient_ok : (List.range 1797).all (fun q => decide (0<det2 (sub2 ((triL q).getD 1 (0,0)) ((triL q).getD 0 (0,0)))
    (sub2 ((triL q).getD 2 (0,0)) ((triL q).getD 0 (0,0)))))=true := by decide +kernel

/-- **The last conjunct of `x1Core` on the recorded triangles reduces to the listed contacts.** -/
theorem final_of_contacts (hsep : SepCore) (value : Nat → Nat → Q2) (inB : Nat → Bool)
    (hB : ∀ q, q<1797 → inB q=bList.contains q)
    (hacc : ∀ c, c∈candFlat → acceptFirstOrder (expectC (triL c.2.1) (triL c.1) c.2.2.1 c.2.2.2)
      (fun r => det2 r.2.2 (sub2 (value c.1 r.2.1) (value c.2.1 r.1)))=true) :
    (List.range 1797).all (fun f => inB f || (List.range 1797).all (fun g => !inB g ||
      acceptFirstOrder (classifyPair (triL f) (triL g))
        (fun r => det2 r.2.2 (sub2 (value g r.2.1) (value f r.1)))))=true := by
  apply List.all_eq_true.mpr
  intro f hf
  have hf' := List.mem_range.mp hf
  cases hif : inB f
  · rw [Bool.false_or]
    apply List.all_eq_true.mpr
    intro g hg
    have hg' := List.mem_range.mp hg
    cases hig : inB g
    · rfl
    · rw [Bool.not_true, Bool.false_or]
      rw [flat_classify hsep g (by rw [← hB g hg']; exact hig) f hf' (by rw [← hB f hf']; exact hif)]
      unfold expectFG
      cases hfd : candFlat.find? (fun c => c.1==g && c.2.1==f) with
      | none => rfl
      | some c =>
        obtain ⟨hc, hcg, hcf⟩ := find_spec f g c hfd
        subst hcg; subst hcf
        exact hacc c hc
  · rfl

/-- The three-tree facts of `e0` used by `x1Core`: three parts, the bridges in distinct parts, and
assembly B (the part of the first bridge) is the recorded `bList`. -/
def PartsE0 : Prop :=
  let bridges := [0,1,2].map (fun c => (I0 (portIdx c)).1)
  let parts := (ufTreeParts 1797 allList (selEdges 1 e0 allV)).getD []
  parts.length=3 ∧ partIdx parts (bridges.getD 0 0)≠partIdx parts (bridges.getD 1 0) ∧
    partIdx parts (bridges.getD 0 0)≠partIdx parts (bridges.getD 2 0) ∧
    partIdx parts (bridges.getD 1 0)≠partIdx parts (bridges.getD 2 0) ∧
    ∀ q, q<1797 → (partIdx parts q==partIdx parts (bridges.getD 0 0))=bList.contains q

/-- **`x1Core` at `e0` on the recorded triangles**, from the three-tree facts, the field, the hinge
test and the first-order acceptance of the 1,075 listed contacts. -/
theorem x1Core_e0 (hsep : SepCore) (field : Nat → Option (Rat × Q2)) (value : Nat → Nat → Q2) (hinge : Bool)
    (hParts : PartsE0) (hField : ∀ q, q<1797 → (field q).isSome=true) (hHinge : hinge=true)
    (hacc : ∀ c, c∈candFlat → acceptFirstOrder (expectC (triL c.2.1) (triL c.1) c.2.2.1 c.2.2.2)
      (fun r => det2 r.2.2 (sub2 (value c.1 r.2.1) (value c.2.1 r.1)))=true) :
    x1Core triL field value hinge 1 e0=true := by
  obtain ⟨h3, h01, h02, h12, hB⟩ := hParts
  unfold x1Core
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨h3, h01⟩, h02⟩, h12⟩, orient_ok⟩, ?_⟩, hHinge⟩, ?_⟩
  · exact List.all_eq_true.mpr (fun q hq => hField q (List.mem_range.mp hq))
  · exact final_of_contacts hsep value _ hB hacc

end ConvexUnfolding.SectionI.CanB
