module

public import ConvexUnfolding.Nets.Guards.GuardForest
public import ConvexUnfolding.Nets.Fibers.MaskCuts
public import ConvexUnfolding.Nets.Fibers.H2Witness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# FHT Theorem H1 per guard, with its geometric inputs as explicit hypotheses (`H1GuardSpec`)

Vocabulary (mesh labels of the `ExteriorMesh`, mask bits in the sorted label order
`fullLabels N`, as in FIB's `MaskCuts.Kmask`):
* `KeptM N m u v`: the label `(min u v, max u v)` is an edge label at some position `p` and the bit of
  `m` at `p` is `1` (retained hinge); `keptM_iff`: this is "is a label and not `Kmask`" (FIB's cut
  relation);
* `GuardConnected N m j` / `GuardAcyclic N m j`: the retained hinges inside guard `j` connect its 137
  faces / contain no cycle (`Dual.Conn` / `Dual.Forest` on `guardFaces N j`);
* `GuardCut N m j par`: the interior cut edges of guard `j` are exactly the parent edges of `par`
  (read through `guardLabel N j`); `EdgeFires`, `HubFires`: a frozen tag fires for `par`;
* `CutWitness mesh X`: the hypotheses of FIB's `H2W.cut_check_false` (the cut-edge midpoint witness,
  which is also the edge witness of FHT Theorem H1), i.e. Theorem T in corollary form (`H2W.CorT`,
  TT's `corT_con_body` / `corT_of_corTF` supply it), the two cut rows `Γ < D1` and four side reserves
  `C < D0` at a cut edge.

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound` only):
* `guard_fires`: a connected acyclic guard has a rim forest `par` with `GuardCut` that fires a tag;
* `cutWitness_reject`: a `CutWitness` of a `MaskUnfolding` rejects the mask (FIB's `cut_check_false`,
  TT's `mask_check_false_of_overlap`);
* **`h1_guard`** (FHT Theorem H1 for one guard, conditional): if the mask is accepted, `X` is a
  `MaskUnfolding`, the guard is acyclic, every fired edge tag yields a `CutWitness` (Lemma H1.2
  geometric half + Lemma H1.3 + Theorem T) and every fired hub tag yields an `OverlapWitness` (hub
  witness `q = r + t c₁`), then the guard is **not** connected;
* `h1GuardSpec_of`: the same for a family of meshes, giving `H1GuardSpec`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.H1Cert.Dual
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib

/-- Retained hinge of the mask `m` (mesh with `N` sources). -/
def KeptM (N : Nat) (m : List Bool) (u v : Nat) : Prop :=
  ∃ p, p < (ExteriorMesh.fullLabels N).length ∧
    (ExteriorMesh.fullLabels N).getD p (0, 0) = (min u v, max u v) ∧
    ConvexUnfolding.SectionG.SourcePatchDual.bit m p = true

theorem keptM_symm (N : Nat) (m : List Bool) : Symm (KeptM N m) := by
  rintro u v ⟨p, hp, hl, hb⟩
  exact ⟨p, hp, by rw [hl, Nat.min_comm, Nat.max_comm], hb⟩

/-- On mesh labels, retained = not cut (FIB's `Kmask`). -/
theorem keptM_iff (N : Nat) (m : List Bool) (u v : Nat) :
    KeptM N m u v ↔ (∃ p, p < (ExteriorMesh.fullLabels N).length ∧
      (ExteriorMesh.fullLabels N).getD p (0, 0) = (min u v, max u v)) ∧ ¬ MC.Kmask N m u v := by
  constructor
  · rintro ⟨p, hp, hl, hb⟩
    refine ⟨⟨p, hp, hl⟩, fun ⟨p', hp', hl', hb'⟩ => ?_⟩
    have e : p = p' := ((MC.fullLabels_nodup N).getD_inj hp hp').1 (hl.trans hl'.symm)
    rw [e, hb'] at hb
    exact Bool.noConfusion hb
  · rintro ⟨⟨p, hp, hl⟩, hk⟩
    refine ⟨p, hp, hl, ?_⟩
    cases e : ConvexUnfolding.SectionG.SourcePatchDual.bit m p
    · exact absurd ⟨p, hp, hl, e⟩ hk
    · rfl

/-- The retained hinges inside guard `j` connect its 137 faces. -/
def GuardConnected (N : Nat) (m : List Bool) (j : Nat) : Prop := Conn mem3 (KeptM N m) (· ∈ guardFaces N j)

/-- The retained hinges inside guard `j` contain no cycle. -/
def GuardAcyclic (N : Nat) (m : List Bool) (j : Nat) : Prop := Forest mem3 (KeptM N m) (· ∈ guardFaces N j)

/-- The interior cut edges of guard `j` are exactly the parent edges of `par`. -/
def GuardCut (N : Nat) (m : List Bool) (j : Nat) (par : Nat → Nat) : Prop :=
  ∀ x y, x < 71 → y < 71 →
    ((IntEdge mem3 (· ∈ guardFaces N j) (guardLabel N j x) (guardLabel N j y) ∧
        ¬ KeptM N m (guardLabel N j x) (guardLabel N j y)) ↔
      ((IsHelper x ∧ par x = y) ∨ (IsHelper y ∧ par y = x)))

/-- The edge tag `t = (x, y, I, O)` fires for `par`. -/
def EdgeFires (par : Nat → Nat) (t : Nat × Nat × Nat × Nat) : Prop :=
  par t.1 = t.2.1 ∧ (∀ z ∈ members t.2.2.1 t.1, Anc par t.1 z) ∧ (∀ z ∈ members t.2.2.2 t.1, ¬ Anc par t.1 z)

/-- The hub tag `t = (s, I, O)` fires for `par`. -/
def HubFires (par : Nat → Nat) (t : Nat × Nat × Nat) : Prop :=
  arcB (par 3) = !(t.1 == 1) ∧ (∀ z ∈ members t.2.1 3, Sec par t.1 z) ∧ (∀ z ∈ members t.2.2 3, ¬ Sec par t.1 z)

/-- **A connected acyclic guard fires a frozen tag of its cut forest.** -/
theorem guard_fires (N : Nat) (m : List Bool) (j : Nat) (hj : j < 13) (hc : GuardConnected N m j)
    (hF : GuardAcyclic N m j) :
    ∃ par : Nat → Nat, IsRimForest par ∧ GuardCut N m j par ∧
      ((∃ t, t ∈ edgeTags ∧ EdgeFires par t) ∨ (∃ t, t ∈ hubTags ∧ HubFires par t)) := by
  obtain ⟨par, hR, hcut, htag⟩ := guard_rimForest N j hj (KeptM N m) (keptM_symm N m) hc hF
  exact ⟨par, hR, hcut, htag⟩

/-- The hypotheses of FIB's `H2W.cut_check_false` at some cut edge of the unfolding `X`. -/
def CutWitness (mesh : MaskAdapter.Mesh) (X : Nat → Triangle Rat) : Prop :=
  ∃ (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (Adm : Rat × Rat × Rat → Prop)
    (C Γ : Rat) (L Rt : Nat) (lam : Rat),
    H2W.CorT X Lay V Adm C Γ ∧ L < mesh.faces.length ∧ Rt < mesh.faces.length ∧ L ≠ Rt ∧
    0 < lam ∧ lam < 1 ∧ Adm H2W.e0 ∧ Adm H2W.e1 ∧ Adm H2W.e2 ∧ Adm (1 - lam, lam, 0) ∧
    Adm (lam, 1 - lam, 0) ∧ ((Lay Rt).a = (Lay L).b ∧ (Lay Rt).b = (Lay L).a) ∧
    0 < orient (X L).a (X L).b (X L).c ∧ 0 < orient (X Rt).a (X Rt).b (X Rt).c ∧
    Γ < D1val Lay V L Rt H2W.e0 H2W.e1 (lam, 1 - lam, 0) ∧
    Γ < D1val Lay V Rt L H2W.e0 H2W.e1 (1 - lam, lam, 0) ∧
    C < Dval Lay L Rt H2W.e1 H2W.e2 (lam, 1 - lam, 0) ∧ C < Dval Lay L Rt H2W.e2 H2W.e0 (lam, 1 - lam, 0) ∧
    C < Dval Lay Rt L H2W.e1 H2W.e2 (1 - lam, lam, 0) ∧ C < Dval Lay Rt L H2W.e2 H2W.e0 (1 - lam, lam, 0)

/-- A cut-edge witness rejects the mask. -/
theorem cutWitness_reject (mesh : MaskAdapter.Mesh) (mask : List Bool) (X : Nat → Triangle Rat)
    (hu : MaskUnfolding mesh mask X) (hw : CutWitness mesh X) : MaskAdapter.check mesh mask = false := by
  obtain ⟨Lay, V, Adm, C, Γ, L, Rt, lam, hT, hL, hR, hLR, hl0, hl1, hA0, hA1, hA2, hAL, hAR, hgl,
    hccwL, hccwR, hcutL, hcutR, hsL1, hsL2, hsR1, hsR2⟩ := hw
  exact H2W.cut_check_false mesh mask X Lay hu V Adm C Γ hT L Rt hL hR hLR lam hl0 hl1 hA0 hA1 hA2 hAL hAR
    hgl hccwL hccwR hcutL hcutR hsL1 hsL2 hsR1 hsR2

/-- **FHT Theorem H1 for one guard (conditional).** An accepted mask whose unfolding `X` turns every
fired edge tag into a cut-edge witness and every fired hub tag into an overlap does not connect
the guard through its own retained hinges (if these are acyclic). -/
theorem h1_guard (mesh : MaskAdapter.Mesh) (m : List Bool) (N j : Nat) (hj : j < 13)
    (X : Nat → Triangle Rat) (hu : MaskUnfolding mesh m X) (hcheck : MaskAdapter.check mesh m = true)
    (hacyc : GuardAcyclic N m j)
    (hE : ∀ par, IsRimForest par → GuardCut N m j par → ∀ t, t ∈ edgeTags → EdgeFires par t →
      CutWitness mesh X)
    (hH : ∀ par, IsRimForest par → GuardCut N m j par → ∀ t, t ∈ hubTags → HubFires par t →
      OverlapWitness mesh.faces.length X) :
    ¬ GuardConnected N m j := by
  intro hc
  obtain ⟨par, hR, hcut, htag⟩ := guard_fires N m j hj hc hacyc
  have hfalse : MaskAdapter.check mesh m = false := by
    rcases htag with ⟨t, ht, hf⟩ | ⟨t, ht, hf⟩
    · exact cutWitness_reject mesh m X hu (hE par hR hcut t ht hf)
    · exact mask_check_false_of_overlap mesh m X hu (hH par hR hcut t ht hf)
  rw [hcheck] at hfalse
  exact Bool.noConfusion hfalse

/-- **H1 for the accepted masks of a family of meshes** (the design notes §3): no guard of an accepted
mask is connected through its own retained hinges. `srcN x` is the number of sources of input `x`,
`Acc x` the inputs considered (e.g. `parse x = some src`). -/
def H1GuardSpec (meshOf : List Bool → MaskAdapter.Mesh) (srcN : List Bool → Nat)
    (Acc : List Bool → Prop) : Prop :=
  ∀ x, Acc x → ∀ m, MaskAdapter.check (meshOf x) m = true → ∀ j, j < 13 → ¬ GuardConnected (srcN x) m j

/-- `H1GuardSpec` from its four named inputs. -/
theorem h1GuardSpec_of (meshOf : List Bool → MaskAdapter.Mesh) (srcN : List Bool → Nat)
    (Acc : List Bool → Prop)
    (hU : ∀ x, Acc x → ∀ m, MaskAdapter.check (meshOf x) m = true →
      ∃ X : Nat → Triangle Rat, MaskUnfolding (meshOf x) m X)
    (hacyc : ∀ x, Acc x → ∀ m, MaskAdapter.check (meshOf x) m = true → ∀ j, j < 13 →
      GuardAcyclic (srcN x) m j)
    (hE : ∀ x, Acc x → ∀ m (X : Nat → Triangle Rat), MaskAdapter.check (meshOf x) m = true →
      MaskUnfolding (meshOf x) m X → ∀ j, j < 13 → ∀ par, IsRimForest par → GuardCut (srcN x) m j par →
      ∀ t, t ∈ edgeTags → EdgeFires par t → CutWitness (meshOf x) X)
    (hH : ∀ x, Acc x → ∀ m (X : Nat → Triangle Rat), MaskAdapter.check (meshOf x) m = true →
      MaskUnfolding (meshOf x) m X → ∀ j, j < 13 → ∀ par, IsRimForest par → GuardCut (srcN x) m j par →
      ∀ t, t ∈ hubTags → HubFires par t → OverlapWitness (meshOf x).faces.length X) :
    H1GuardSpec meshOf srcN Acc := by
  intro x hx m hcheck j hj
  obtain ⟨X, hu⟩ := hU x hx m hcheck
  exact h1_guard (meshOf x) m (srcN x) j hj X hu hcheck (hacyc x hx m hcheck j hj)
    (hE x hx m X hcheck hu j hj) (hH x hx m X hcheck hu j hj)

end ConvexUnfolding.SectionI.H1Cert
