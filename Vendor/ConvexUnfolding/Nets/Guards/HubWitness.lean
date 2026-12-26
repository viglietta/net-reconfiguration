module

public import ConvexUnfolding.Nets.Guards.AcycGuard
public import ConvexUnfolding.Nets.PropW.Expansion

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The hub witness of FHT Theorem H1 (Theorem T as a parameter), and `H1GuardSpec` from named witnesses

FHT §6.2, hub case: a point `q` carried by the face `f = (3,0,4)` with positive barycentric weights `wq`
(FHT: `(1 − tη − tβ, tη, tβ)`) develops to `Yp = carry (X f) wq`, interior to the developed `f`; the
three determinants of `Yp` against the directed edges of the developed `f' = (3,14,15)` are positive by
Theorem T in its first-order form, once the first-order rows `s·D0 + t·D1 > Γ·t` hold.

**Theorem T is a parameter**, in the first-order form of TT's `theoremT_FHT` conclusion:
`ThmTF F X Lay V Adm s t Γ` says `|Dval X f g wa wb wc − s·Dval Lay f g wa wb wc − t·D1val Lay V f g wa wb wc| ≤ Γ·t`
for faces `< F` and admissible weights (`s = 1 − t·κ_root` in TT). FIB's `CorT` (Corollary T (i)/(ii))
does not suffice for the hub: there the layout determinant at the edges through `r = P_3` is `O(t)`, neither
`0` nor above the Corollary T (i) threshold.

Proved (axioms `propext`, `Classical.choice`, `Quot.sound` only):
* `orient_carry_ab/bc/ca`, `interior_of_orient`;
* **`hub_witness`** (shape of FIB's `H2W.cut_witness`): under `ThmTF`, `0 < wq` componentwise with
  `Bary wq`, admissibility of `e0, e1, e2, wq`, positive orientation of the developed `f`, and the three
  hub rows `Γ·t < s·Dval Lay f' f e_k e_{k+1} wq + t·D1val Lay V f' f e_k e_{k+1} wq`, the developed `f`
  and `f'` have a common interior point (`OverlapWitness`);
* `HubWitness`, `hubWitness_overlap`, `hubWitness_reject` (with TT's `mask_check_false_of_overlap`);
* **`h1GuardSpec_of_witnesses`**: `H1GuardSpec` from `RealisesLayout` (gives `hacyc`, `ConvexUnfolding.Nets.Guards.AcycGuard`),
  `UnfoldSpec` (`hU`), fired edge tags ⇒ `CutWitness` (`hE`), fired hub tags ⇒ `HubWitness` (`hH`).

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert.Hub
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.H1Cert

/-- **Theorem T, first-order form (parameter; shape of TT's `theoremT_FHT` conclusion).** -/
def ThmTF (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (s t Γ : Rat) : Prop :=
  ∀ f g wa wb wc, f < F → g < F → Adm wa → Adm wb → Adm wc →
    (Dval X f g wa wb wc - s * Dval Lay f g wa wb wc - t * D1val Lay V f g wa wb wc).abs ≤ Γ * t

theorem orient_carry_ab (t : Triangle Rat) (w : Rat × Rat × Rat) (h : w.1 + w.2.1 + w.2.2 = 1) :
    orient t.a t.b (carry t w) = w.2.2 * orient t.a t.b t.c := by
  obtain ⟨w1, w2, w3⟩ := w
  unfold carry combination orient; simp only at h ⊢; grind

theorem orient_carry_bc (t : Triangle Rat) (w : Rat × Rat × Rat) (h : w.1 + w.2.1 + w.2.2 = 1) :
    orient t.b t.c (carry t w) = w.1 * orient t.a t.b t.c := by
  obtain ⟨w1, w2, w3⟩ := w
  unfold carry combination orient; simp only at h ⊢; grind

theorem orient_carry_ca (t : Triangle Rat) (w : Rat × Rat × Rat) (h : w.1 + w.2.1 + w.2.2 = 1) :
    orient t.c t.a (carry t w) = w.2.1 * orient t.a t.b t.c := by
  obtain ⟨w1, w2, w3⟩ := w
  unfold carry combination orient; simp only at h ⊢; grind

/-- Three positive edge orientations give an interior point. -/
theorem interior_of_orient (t : Triangle Rat) (p : Point Rat) (h1 : 0 < orient t.a t.b p)
    (h2 : 0 < orient t.b t.c p) (h3 : 0 < orient t.c t.a p) : Interior t p := by
  have hs : StrictEdges t p := ⟨h1, h2, h3⟩
  have hsum := orientation_sum t p
  have hccw : Counterclockwise t := by
    unfold Counterclockwise; obtain ⟨a, b, c⟩ := hs; grind
  exact (interior_iff_strictEdges t p hccw).mpr hs

theorem pos_of_row (D D0 D1 s t Γ : Rat) (h : (D - s * D0 - t * D1).abs ≤ Γ * t)
    (hrow : Γ * t < s * D0 + t * D1) : 0 < D := by
  have h2 := ConvexUnfolding.SectionI.PropW.neg_abs_le (D - s * D0 - t * D1)
  grind

/-- **The hub witness (Theorem T as parameter).** -/
theorem hub_witness (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Rat × Rat × Rat → Prop) (s t Γ : Rat) (hT : ThmTF F X Lay V Adm s t Γ)
    (f f' : Nat) (hf : f < F) (hf' : f' < F) (hne : f ≠ f') (wq : Rat × Rat × Rat)
    (hbq : wq.1 + wq.2.1 + wq.2.2 = 1) (hq1 : 0 < wq.1) (hq2 : 0 < wq.2.1) (hq3 : 0 < wq.2.2)
    (hA0 : Adm H2W.e0) (hA1 : Adm H2W.e1) (hA2 : Adm H2W.e2) (hAq : Adm wq)
    (hccw : 0 < orient (X f).a (X f).b (X f).c)
    (r01 : Γ * t < s * Dval Lay f' f H2W.e0 H2W.e1 wq + t * D1val Lay V f' f H2W.e0 H2W.e1 wq)
    (r12 : Γ * t < s * Dval Lay f' f H2W.e1 H2W.e2 wq + t * D1val Lay V f' f H2W.e1 H2W.e2 wq)
    (r20 : Γ * t < s * Dval Lay f' f H2W.e2 H2W.e0 wq + t * D1val Lay V f' f H2W.e2 H2W.e0 wq) :
    OverlapWitness F X := by
  have c1 := pos_of_row _ _ _ s t Γ (hT f' f H2W.e0 H2W.e1 wq hf' hf hA0 hA1 hAq) r01
  have c2 := pos_of_row _ _ _ s t Γ (hT f' f H2W.e1 H2W.e2 wq hf' hf hA1 hA2 hAq) r12
  have c3 := pos_of_row _ _ _ s t Γ (hT f' f H2W.e2 H2W.e0 wq hf' hf hA2 hA0 hAq) r20
  rw [H2W.dval_orient, H2W.carry_e0, H2W.carry_e1] at c1
  rw [H2W.dval_orient, H2W.carry_e1, H2W.carry_e2] at c2
  rw [H2W.dval_orient, H2W.carry_e2, H2W.carry_e0] at c3
  refine ⟨f, f', carry (X f) wq, hf, hf', hne, interior_of_orient _ _ ?_ ?_ ?_,
    interior_of_orient _ _ c1 c2 c3⟩
  · rw [orient_carry_ab _ _ hbq]; exact Rat.mul_pos hq3 hccw
  · rw [orient_carry_bc _ _ hbq]; exact Rat.mul_pos hq1 hccw
  · rw [orient_carry_ca _ _ hbq]; exact Rat.mul_pos hq2 hccw

/-- The hypotheses of `hub_witness` for some pair of faces of the mesh. -/
def HubWitness (mesh : MaskAdapter.Mesh) (X : Nat → Triangle Rat) : Prop :=
  ∃ (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (Adm : Rat × Rat × Rat → Prop)
    (s t Γ : Rat) (f f' : Nat) (wq : Rat × Rat × Rat),
    ThmTF mesh.faces.length X Lay V Adm s t Γ ∧ f < mesh.faces.length ∧ f' < mesh.faces.length ∧ f ≠ f' ∧
    wq.1 + wq.2.1 + wq.2.2 = 1 ∧ 0 < wq.1 ∧ 0 < wq.2.1 ∧ 0 < wq.2.2 ∧
    Adm H2W.e0 ∧ Adm H2W.e1 ∧ Adm H2W.e2 ∧ Adm wq ∧ 0 < orient (X f).a (X f).b (X f).c ∧
    Γ * t < s * Dval Lay f' f H2W.e0 H2W.e1 wq + t * D1val Lay V f' f H2W.e0 H2W.e1 wq ∧
    Γ * t < s * Dval Lay f' f H2W.e1 H2W.e2 wq + t * D1val Lay V f' f H2W.e1 H2W.e2 wq ∧
    Γ * t < s * Dval Lay f' f H2W.e2 H2W.e0 wq + t * D1val Lay V f' f H2W.e2 H2W.e0 wq

theorem hubWitness_overlap (mesh : MaskAdapter.Mesh) (X : Nat → Triangle Rat) (h : HubWitness mesh X) :
    OverlapWitness mesh.faces.length X := by
  obtain ⟨Lay, V, Adm, s, t, Γ, f, f', wq, hT, hf, hf', hne, hbq, hq1, hq2, hq3, hA0, hA1, hA2, hAq, hccw,
    r01, r12, r20⟩ := h
  exact hub_witness _ X Lay V Adm s t Γ hT f f' hf hf' hne wq hbq hq1 hq2 hq3 hA0 hA1 hA2 hAq hccw r01 r12 r20

theorem hubWitness_reject (mesh : MaskAdapter.Mesh) (mask : List Bool) (X : Nat → Triangle Rat)
    (hu : MaskUnfolding mesh mask X) (h : HubWitness mesh X) : MaskAdapter.check mesh mask = false :=
  mask_check_false_of_overlap mesh mask X hu (hubWitness_overlap mesh X h)


def UnfoldSpec (meshOf : List Bool → MaskAdapter.Mesh) (Acc : List Bool → Prop) : Prop :=
  ∀ x, Acc x → ∀ m, MaskAdapter.check (meshOf x) m = true → ∃ X : Nat → Triangle Rat, MaskUnfolding (meshOf x) m X

/-- **`H1GuardSpec` from the layout contract and the three named witness inputs.** -/
theorem h1GuardSpec_of_witnesses (meshOf : List Bool → MaskAdapter.Mesh) (srcN : List Bool → Nat)
    (Acc : List Bool → Prop)
    (hR : ∀ x, Acc x → ConvexUnfolding.SectionI.CanB.RealisesLayout (meshOf x) (srcN x)
      (ConvexUnfolding.SectionH.CountingExterior.ExteriorCount.layout (srcN x)))
    (hU : UnfoldSpec meshOf Acc)
    (hE : ∀ x, Acc x → ∀ m (X : Nat → Triangle Rat), MaskAdapter.check (meshOf x) m = true →
      MaskUnfolding (meshOf x) m X → ∀ j, j < 13 → ∀ par, IsRimForest par → GuardCut (srcN x) m j par →
      ∀ t, t ∈ edgeTags → EdgeFires par t → CutWitness (meshOf x) X)
    (hH : ∀ x, Acc x → ∀ m (X : Nat → Triangle Rat), MaskAdapter.check (meshOf x) m = true →
      MaskUnfolding (meshOf x) m X → ∀ j, j < 13 → ∀ par, IsRimForest par → GuardCut (srcN x) m j par →
      ∀ t, t ∈ hubTags → HubFires par t → HubWitness (meshOf x) X) :
    H1GuardSpec meshOf srcN Acc :=
  Acyc.h1GuardSpec_of_layout meshOf srcN Acc hR hU hE
    (fun x hx m X hc hu j hj par hp hcut t ht hf => hubWitness_overlap _ X (hH x hx m X hc hu j hj par hp hcut t ht hf))

end ConvexUnfolding.SectionI.H1Cert.Hub
