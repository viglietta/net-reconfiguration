module

public import ConvexUnfolding.Nets.Strong.MeshGlue
public import ConvexUnfolding.Nets.PropW.X2Reduce

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# First-order certificates whose zero comparisons are identities give strong contact

Module `ConvexUnfolding.Nets.Strong.StrictCert`,
namespace `ConvexUnfolding.SectionI.Strong.StrictCert`.

This is the exact planar core of the strong notion's finite-height arguments:
the design notes Lemma 3.3 (a separating certificate with only type (s)/(r) comparisons
separates the *closed* triangles), and §4.2 (B⁺2)–(B⁺3) (in a certificate of a non-glued pair
every zero comparison is row-certified, hence strictly positive at finite height; the only
comparisons allowed to stay zero are identities between identified corners).

**Certificate.** `GlueCert E o s t g`: with `side E o p = det(E, p − o)` (W's
`PropW.side`), every corner of `s` has `side ≤ 0`, every corner of `t` has `side ≥ 0`, and every
corner of `t` with `side = 0` *coincides with a corner of `s` marked by `g`*. With `g` the glue
mask, the third clause says exactly: "every comparison that is zero is an identity between
identified corners". If `t` has no zero corner (all comparisons strict, Lemma 3.3), the third
clause is vacuous (`glueCert_of_strict`).

Proved (exact, over `ℚ`):

* `contactGlued_of_cert : GlueCert E o s t g → ContactGlued s t g`
  (closed triangles meet only inside the hull of the marked corners of `s`);
* `contactGlued_of_strict`: strict separation gives `ContactGlued s t g` for every `g`
  (closed disjointness: Lemma 3.3's conclusion);
* `glueCert_weak`: a certificate is a weak separator in W's sense, so W's
  `geometric_of_separated` applies (strong obligations imply the weak ones);
* **`strong_check_of_certs`** (strong analogue of W's `geometric_of_separated`): on a valid
  mesh with a valid route, a rational development `q` in the original numbering with the
  retained labelled edges glued (`MaskGlued`), the physical metrics, and, after an injective
  combination-preserving normalisation `f`, a certificate for every ordered pair of distinct
  faces with the **union-find glue mask in the original numbering**
  (`MeshGlue.meshGlueB m mask i j`), gives `StrongTarget.check m mask = true` (hence also the
  weak `MaskAdapter.check`).

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.StrictCert

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.AffineNormalization ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI.PropW (side side_combination side_neg geometric_of_separated)
open ConvexUnfolding.SectionI.Strong.ClosedContact
open ConvexUnfolding.SectionI.Strong.StrongTreeChecker
open ConvexUnfolding.SectionI.Strong.MeshGlue

/-! ### The planar lemma -/

/-- A first-order separating certificate whose zero comparisons are identities. -/
def GlueCert (E o : Point Rat) (s t : Triangle Rat) (g : Fin 3 → Bool) : Prop :=
  (∀ k : Fin 3, side E o (corner s k)≤0) ∧ (∀ k : Fin 3, 0≤side E o (corner t k)) ∧
  (∀ k : Fin 3, side E o (corner t k)=0 → ∃ k' : Fin 3, g k'=true ∧ corner s k'=corner t k)

/-- Weighted hull membership (weight `α`; vacuous when `α = 0`). -/
def WHull (s : Triangle Rat) (g : Fin 3 → Bool) (α : Rat) (x : Point Rat) : Prop :=
  ∃ a b c : Rat, 0≤a ∧ 0≤b ∧ 0≤c ∧ α*(a+b+c)=α ∧
    α*x.1=α*(combination s a b c).1 ∧ α*x.2=α*(combination s a b c).2 ∧
    ∀ k : Fin 3, g k=false → pick k a b c=0

theorem whull_zero (s : Triangle Rat) (g : Fin 3 → Bool) (x : Point Rat) : WHull s g 0 x :=
  ⟨0, 0, 0, Rat.le_refl, Rat.le_refl, Rat.le_refl, by simp, by simp, by simp,
    fun k _ => by rcases ClosedContact.fin3_cases k with rfl|rfl|rfl <;> rfl⟩

theorem whull_of_inHull (s : Triangle Rat) (g : Fin 3 → Bool) (α : Rat) (x : Point Rat)
    (h : InHull s g x) : WHull s g α x := by
  obtain ⟨a, b, c, ha, hb, hc, hs, hx, hk⟩ := h
  exact ⟨a, b, c, ha, hb, hc, by rw [hs]; simp, by rw [hx], by rw [hx], hk⟩

theorem inHull_corner (s : Triangle Rat) (g : Fin 3 → Bool) (k : Fin 3) (hk : g k=true) :
    InHull s g (corner s k) := by
  rcases ClosedContact.fin3_cases k with rfl|rfl|rfl
  · refine ⟨1, 0, 0, by decide, Rat.le_refl, Rat.le_refl, by grind, ?_, ?_⟩
    · simp only [corner, combination]; apply Prod.ext <;> simp <;> grind
    · intro j hj; rcases ClosedContact.fin3_cases j with rfl|rfl|rfl
      · rw [hk] at hj; cases hj
      all_goals rfl
  · refine ⟨0, 1, 0, Rat.le_refl, by decide, Rat.le_refl, by grind, ?_, ?_⟩
    · simp only [corner, combination]; apply Prod.ext <;> simp <;> grind
    · intro j hj; rcases ClosedContact.fin3_cases j with rfl|rfl|rfl
      · rfl
      · rw [hk] at hj; cases hj
      · rfl
  · refine ⟨0, 0, 1, Rat.le_refl, Rat.le_refl, by decide, by grind, ?_, ?_⟩
    · simp only [corner, combination]; apply Prod.ext <;> simp <;> grind
    · intro j hj; rcases ClosedContact.fin3_cases j with rfl|rfl|rfl
      · rfl
      · rfl
      · rw [hk] at hj; cases hj

theorem pick_lin (k : Fin 3) (α β γ a1 b1 c1 a2 b2 c2 a3 b3 c3 : Rat) :
    pick k (α*a1+β*a2+γ*a3) (α*b1+β*b2+γ*b3) (α*c1+β*c2+γ*c3)=
      α*pick k a1 b1 c1+β*pick k a2 b2 c2+γ*pick k a3 b3 c3 := by
  rcases ClosedContact.fin3_cases k with rfl|rfl|rfl <;> rfl

/-- Convex combinations of weighted hull points are in the hull. -/
theorem inHull_of_whull (s : Triangle Rat) (g : Fin 3 → Bool) (x y z : Point Rat) (α β γ : Rat)
    (hα : 0≤α) (hβ : 0≤β) (hγ : 0≤γ) (hs : α+β+γ=1)
    (hx : WHull s g α x) (hy : WHull s g β y) (hz : WHull s g γ z) :
    InHull s g (combination ⟨x, y, z⟩ α β γ) := by
  obtain ⟨a1, b1, c1, ha1, hb1, hc1, hs1, hx1, hx2, hk1⟩ := hx
  obtain ⟨a2, b2, c2, ha2, hb2, hc2, hs2, hy1, hy2, hk2⟩ := hy
  obtain ⟨a3, b3, c3, ha3, hb3, hc3, hs3, hz1, hz2, hk3⟩ := hz
  refine ⟨α*a1+β*a2+γ*a3, α*b1+β*b2+γ*b3, α*c1+β*c2+γ*c3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg hα ha1) (Rat.mul_nonneg hβ ha2)) (Rat.mul_nonneg hγ ha3)
  · exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg hα hb1) (Rat.mul_nonneg hβ hb2)) (Rat.mul_nonneg hγ hb3)
  · exact Rat.add_nonneg (Rat.add_nonneg (Rat.mul_nonneg hα hc1) (Rat.mul_nonneg hβ hc2)) (Rat.mul_nonneg hγ hc3)
  · grind
  · simp only [combination] at hx1 hx2 hy1 hy2 hz1 hz2 ⊢
    apply Prod.ext <;> simp only <;> grind
  · intro k hk
    rw [pick_lin, hk1 k hk, hk2 k hk, hk3 k hk]; simp only [Rat.mul_zero, Rat.add_zero]

theorem nonneg_sum_zero (x y z : Rat) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (h : x+y+z≤0) :
    x=0 ∧ y=0 ∧ z=0 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Rat.le_antisymm <;> first | assumption | grind

theorem mul_zero_cases (a b : Rat) (h : a*b=0) : a=0 ∨ b=0 := Rat.mul_eq_zero.mp h

/-- **Lemma 3.3 / (B⁺2)–(B⁺3), planar core.** A first-order certificate whose zero comparisons
are identities between marked corners confines the closed contact to the hull of the marked
corners. -/
theorem contactGlued_of_cert (E o : Point Rat) (s t : Triangle Rat) (g : Fin 3 → Bool)
    (h : GlueCert E o s t g) : ContactGlued s t g := by
  obtain ⟨hs, ht, hz⟩ := h
  intro p hps hpt
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hp⟩ := hps
  obtain ⟨α', β', γ', hα', hβ', hγ', hsum', hp'⟩ := hpt
  have e1 := side_combination E o s α β γ hsum
  have e2 := side_combination E o t α' β' γ' hsum'
  rw [← hp] at e1
  rw [← hp'] at e2
  have hsa : side E o s.a≤0 := hs 0
  have hsb : side E o s.b≤0 := hs 1
  have hsc : side E o s.c≤0 := hs 2
  have hta : 0≤side E o t.a := ht 0
  have htb : 0≤side E o t.b := ht 1
  have htc : 0≤side E o t.c := ht 2
  have hle : side E o p≤0 := by
    rw [e1]
    have h1 := Rat.mul_nonneg hα (show (0:Rat)≤-side E o s.a from by grind)
    have h2 := Rat.mul_nonneg hβ (show (0:Rat)≤-side E o s.b from by grind)
    have h3 := Rat.mul_nonneg hγ (show (0:Rat)≤-side E o s.c from by grind)
    grind
  have hA := Rat.mul_nonneg hα' hta
  have hB := Rat.mul_nonneg hβ' htb
  have hC := Rat.mul_nonneg hγ' htc
  obtain ⟨z1, z2, z3⟩ := nonneg_sum_zero _ _ _ hA hB hC (by rw [← e2]; exact hle)
  have w : ∀ (w : Rat) (k : Fin 3), 0≤w → w*side E o (corner t k)=0 → WHull s g w (corner t k) := by
    intro w k _ hw
    rcases mul_zero_cases _ _ hw with h0 | h0
    · rw [h0]; exact whull_zero s g _
    · obtain ⟨k', hk', hc⟩ := hz k h0
      rw [← hc]; exact whull_of_inHull s g w _ (inHull_corner s g k' hk')
  have w0 : WHull s g α' t.a := w α' 0 hα' z1
  have w1 : WHull s g β' t.b := w β' 1 hβ' z2
  have w2 : WHull s g γ' t.c := w γ' 2 hγ' z3
  have := inHull_of_whull s g t.a t.b t.c α' β' γ' hα' hβ' hγ' hsum' w0 w1 w2
  rw [hp']
  exact this

/-- Strict separation (every comparison of `t` strictly positive, Lemma 3.3). -/
theorem glueCert_of_strict (E o : Point Rat) (s t : Triangle Rat) (g : Fin 3 → Bool)
    (hs : ∀ k : Fin 3, side E o (corner s k)≤0) (ht : ∀ k : Fin 3, 0<side E o (corner t k)) :
    GlueCert E o s t g :=
  ⟨hs, fun k => Rat.le_of_lt (ht k), fun k hk => absurd hk (Rat.ne_of_gt (ht k))⟩

/-- **Lemma 3.3's conclusion:** strictly separated closed triangles are disjoint, so they
satisfy the strong pair condition for every glue mask. -/
theorem contactGlued_of_strict (E o : Point Rat) (s t : Triangle Rat) (g : Fin 3 → Bool)
    (hs : ∀ k : Fin 3, side E o (corner s k)≤0) (ht : ∀ k : Fin 3, 0<side E o (corner t k)) :
    ContactGlued s t g :=
  contactGlued_of_cert E o s t g (glueCert_of_strict E o s t g hs ht)

/-- A certificate with the roles of the sides exchanged (negate the direction). -/
theorem glueCert_neg (E o : Point Rat) (s t : Triangle Rat) (g : Fin 3 → Bool)
    (hs : ∀ k : Fin 3, 0≤side E o (corner s k)) (ht : ∀ k : Fin 3, side E o (corner t k)≤0)
    (hz : ∀ k : Fin 3, side E o (corner t k)=0 → ∃ k' : Fin 3, g k'=true ∧ corner s k'=corner t k) :
    GlueCert (-E.1, -E.2) o s t g := by
  refine ⟨fun k => ?_, fun k => ?_, fun k hk => hz k ?_⟩
  · rw [side_neg]; have := hs k; grind
  · rw [side_neg]; have := ht k; grind
  · rw [side_neg] at hk; grind

/-! ### Transport of certificates -/

theorem corner_map (f : Point Rat → Point Rat) (q : Triangle Rat) (k : Fin 3) :
    corner (mapTriangle f q) k=f (corner q k) := by
  rcases ClosedContact.fin3_cases k with rfl|rfl|rfl <;> rfl

theorem map_permute (f : Point Rat → Point Rat) (p : Order) (q : Triangle Rat) :
    mapTriangle f (permute p q)=permute p (mapTriangle f q) := by
  show (⟨f (corner q p.first), f (corner q p.second), f (corner q p.third)⟩ : Triangle Rat)=
    ⟨corner (mapTriangle f q) p.first, corner (mapTriangle f q) p.second, corner (mapTriangle f q) p.third⟩
  rw [corner_map, corner_map, corner_map]

/-- A certificate is invariant under reordering the corners of both triangles. -/
theorem glueCert_permute (E o : Point Rat) (s t : Triangle Rat) (g : Fin 3 → Bool) (p p' : Order)
    (h : GlueCert E o s t g) : GlueCert E o (permute p s) (permute p' t) (fun k => g (p.index k)) := by
  obtain ⟨hs, ht, hz⟩ := h
  refine ⟨fun k => ?_, fun k => ?_, fun k hk => ?_⟩
  · rw [corner_permute]; exact hs _
  · rw [corner_permute]; exact ht _
  · rw [corner_permute] at hk ⊢
    obtain ⟨k', hk', hc⟩ := hz _ hk
    refine ⟨p.inverse.index k', ?_, ?_⟩
    · simp only [index_inverse']; exact hk'
    · rw [corner_permute, index_inverse']; exact hc

/-- A certificate gives a weak separator. -/
theorem glueCert_weak (E o : Point Rat) (s t : Triangle Rat) (g : Fin 3 → Bool) (h : GlueCert E o s t g) :
    side E o s.a≤0 ∧ side E o s.b≤0 ∧ side E o s.c≤0 ∧
      0≤side E o t.a ∧ 0≤side E o t.b ∧ 0≤side E o t.c :=
  ⟨h.1 0, h.1 1, h.1 2, h.2.1 0, h.2.1 1, h.2.1 2⟩

/-! ### The mesh-level statement (strong analogue of W's `geometric_of_separated`) -/

/-- **Certificates in the original numbering, with the union-find glue mask, give strong
acceptance.** -/
theorem strong_check_of_certs (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (hr : RouteValid m mask (traversal m mask)) (q : Nat → Triangle Rat)
    (hglue : MaskGlued m mask q)
    (hdev : ∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (f : Point Rat → Point Rat) (hf : PreservesCombinations f) (hinj : ∀ x y, f x=f y → x=y)
    (hcert : ∀ i j, i<m.faces.length → j<m.faces.length → i≠j →
      ∃ E o : Point Rat, E≠(0,0) ∧ Nondegenerate (mapTriangle f (q i)) ∧
        Nondegenerate (mapTriangle f (q j)) ∧
        GlueCert E o (mapTriangle f (q i)) (mapTriangle f (q j)) (fun c => meshGlueB m mask i j c.val)) :
    StrongTarget.check m mask=true := by
  have hgeo : Geometric (K:=Rat) m mask := by
    refine geometric_of_separated m mask q hglue hdev f hf ?_
    intro i j hi hj hij
    obtain ⟨E, o, hE, hni, hnj, hc⟩ := hcert i j hi hj hij
    obtain ⟨a1, a2, a3, b1, b2, b3⟩ := glueCert_weak E o _ _ _ hc
    exact ⟨E, o, hE, hni, hnj, a1, a2, a3, b1, b2, b3⟩
  have hw : MaskAdapter.check m mask=true := (check_correct (K:=Rat) m mask).mpr ⟨hm, hr, hgeo⟩
  rw [StrongTarget.check_eq, hw, Bool.true_and]
  have hpd : PairwiseDisjoint m.faces.length q := by
    apply PropW.pairwise_of_map f hf
    intro i j hi hj hij
    obtain ⟨E, o, hE, hni, hnj, hc⟩ := hcert i j hi hj hij
    obtain ⟨a1, a2, a3, b1, b2, b3⟩ := glueCert_weak E o _ _ _ hc
    exact PropW.separated_disjoint E o _ _ hE hni hnj a1 a2 a3 b1 b2 b3
  -- the strong record check through `check_correct` with the ordered layout of `q`
  generalize hrdef : traversal m mask = r at hr ⊢
  have hv := records_valid m mask r hm hr
  have hstrong : StrongTreeChecker.check (records m r)=true := by
    apply (StrongTreeChecker.check_correct (K:=Rat) (records m r)).mpr
    obtain ⟨hlen, hsize, hpos, hroot, horder, hcount, hinv, hfor, hlink, hcover⟩ := hr
    have hr' : RouteValid m mask r := ⟨hlen, hsize, hpos, hroot, horder, hcount, hinv, hfor, hlink, hcover⟩
    refine ⟨hv, orderedLayout r q, (maskGlued_iff_tree m mask r hr' q).mp hglue, ?_, ?_, ?_⟩
    · intro i hi
      have hil : i<r.length := by simpa using hi
      rw [face_record m r i hil]
      exact develops_permute _ _ _ (hdev _ (hinv i hil).1)
    · intro i j hi hj hij
      have hil : i<r.length := by simpa using hi
      have hjl : j<r.length := by simpa using hj
      have hsource : (visitAt r i).source≠(visitAt r j).source := by
        intro he; exact hij (route_source_injective m mask r hr' i j hil hjl he)
      exact (disjoint_permute _ _ _ _).mpr (hpd _ _ (hinv i hil).1 (hinv j hjl).1 hsource)
    · intro i j hi hj hij
      have hil : i<r.length := by simpa using hi
      have hjl : j<r.length := by simpa using hj
      have hsource : (visitAt r i).source≠(visitAt r j).source := by
        intro he; exact hij (route_source_injective m mask r hr' i j hil hjl he)
      obtain ⟨E, o, _, _, _, hc⟩ := hcert _ _ (hinv i hil).1 (hinv j hjl).1 hsource
      have hc' := glueCert_permute E o _ _ _ (visitAt r i).order (visitAt r j).order hc
      rw [← map_permute, ← map_permute] at hc'
      have hgm : (fun k : Fin 3 => meshGlueB m mask (visitAt r i).source (visitAt r j).source
          ((visitAt r i).order.index k).val)=glueMask (records m r) i j := by
        funext k; exact (glueMask_eq_uf m mask r hm hr' i j k hil hjl).symm
      rw [hgm] at hc'
      exact (contact_map f hf hinj _ _ _).mp (contactGlued_of_cert E o _ _ _ hc')
  simp only [StrongTreeChecker.check, Bool.and_eq_true] at hstrong
  exact hstrong.2

end ConvexUnfolding.SectionI.Strong.StrictCert
