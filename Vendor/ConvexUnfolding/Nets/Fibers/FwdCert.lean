module

public import ConvexUnfolding.Nets.TheoremT.CorTBridge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# First-order certificates and rejections (AMB Definition 7.1) through Corollary T

AMB §7.2 (the design notes, Definition 7.1) compares a corner `c` of a face `g` with a
line through two points `a, b` carried by a face `f`: type (s) if `|D0| ≥ δ_ref`, type (r) if
`D0 = 0` and `|D1| ≥ μ_*`, with the sign that matters. A *certificate* is a line all of whose
`g`-corners are of type (s)/(r) with the separating sign while the `f`-corners are weakly on the
other side in the layout; a *rejection* gives, for each of the twelve candidate lines (an edge
line or its parallel through the third corner, for the six edges), a corner of the other face of
type (s)/(r) with the non-separating sign.

Here everything is stated with TT's `Dval`, `D1val` and carried weights, and Corollary T enters
as TT's `CorTF` (`ConvexUnfolding.Nets.TheoremT.ConBody`; positive half only, the negative half is derived by swapping
the two line points, `dval_swap`, `d1val_swap`). Thresholds are parameters `ds` (for `δ_ref`)
and `dr` (for `μ_*`); the transfer needs `C < ds` and `Γ < dr`.

Proved (only `propext`, `Classical.choice`, `Quot.sound`):
* `compOK_transfer`: a comparison of type (s)/(r) with sign `s = ±1` gives `0 < s·D` in the
  development `X`;
* `dval_self`: for barycentric weights, `Dval T f f wa wb wc = bdet wa wb wc · orient (T f)`
  (the development is affine on `f`, so `f`'s corners keep their sides);
* `cert_disjoint`: a certificate and `CorTF` give `InteriorsDisjoint (X f) (X g)` (AMB §7.2,
  "a certificate implies that the two triangles of `Dev(m)` have disjoint interiors");
* `rej_overlap`: a rejection, `CorTF` and the separating-axis converse `TriSAT` give a common
  interior point (`OverlapWitness`), hence (`rej_check_false`, TT's
  `mask_check_false_of_overlap`) `MaskAdapter.check = false`.

Proof route: Farkas' lemma for the six strict edge inequalities of
`TriangleDecision.constraints` (two variables), or the classical argument "a weakly separating
line of two interior-disjoint triangles can be translated and rotated to a line parallel to an
edge of one of them, which then is an edge line or the parallel through the opposite corner".
Type (id) comparisons of Definition 7.1 are not modelled (no use of them is needed below).
The global geometric NP/#P classification is **not** proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.FwdK

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib.H2W

/-- Barycentric weight triples. -/
abbrev Wt := Rat × Rat × Rat

/-- The three unit weights (the three corners of a face). -/
def U3 : List Wt := [e0, e1, e2]

/-- The three corners of a triangle. -/
def corners3 (t : Triangle Rat) : List (Point Rat) := [t.a, t.b, t.c]

theorem carry_mem (t : Triangle Rat) (w : Wt) (hw : w ∈ U3) : carry t w ∈ corners3 t := by
  simp only [U3, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · rw [carry_e0]; simp [corners3]
  · rw [carry_e1]; simp [corners3]
  · rw [carry_e2]; simp [corners3]

/-! ## Comparisons of type (s) and (r) -/

/-- A comparison of the corner `wc` of `g` with the line `(wa, wb)` carried by `f`, of type (s)
(`ds ≤ s·D0`) or of type (r) (`D0 = 0`, `dr ≤ s·D1`), with sign `s`. -/
def CompOK (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (f g : Nat) (wa wb wc : Wt)
    (s ds dr : Rat) : Prop :=
  ds ≤ s * Dval Lay f g wa wb wc ∨ (Dval Lay f g wa wb wc = 0 ∧ dr ≤ s * D1val Lay V f g wa wb wc)

theorem dval_swap (X : Nat → Triangle Rat) (f g : Nat) (wa wb wc : Wt) :
    Dval X f g wb wa wc = -Dval X f g wa wb wc := by
  unfold Dval det sub; grind

theorem d1val_swap (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (f g : Nat) (wa wb wc : Wt) :
    D1val Lay V f g wb wa wc = -D1val Lay V f g wa wb wc := by
  unfold D1val det sub; grind

/-- **Signed Corollary T.** A comparison of type (s)/(r) with sign `s = ±1` keeps its sign
strictly in the development. -/
theorem compOK_transfer (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Wt → Prop) (C Γ : Rat) (hT : CorTF F X Lay V Adm C Γ) (f g : Nat) (hf : f < F) (hg : g < F)
    (wa wb wc : Wt) (ha : Adm wa) (hb : Adm wb) (hc : Adm wc) (s ds dr : Rat) (hs : s = 1 ∨ s = -1)
    (hC : C < ds) (hΓ : Γ < dr) (h : CompOK Lay V f g wa wb wc s ds dr) :
    0 < s * Dval X f g wa wb wc := by
  rcases hs with rfl | rfl
  · rcases h with h | ⟨h0, h1⟩
    · have := hT.1 f g wa wb wc hf hg ha hb hc (by grind)
      grind
    · have := hT.2 f g wa wb wc hf hg ha hb hc h0 (by grind)
      grind
  · rcases h with h | ⟨h0, h1⟩
    · have := hT.1 f g wb wa wc hf hg hb ha hc (by rw [dval_swap]; grind)
      rw [dval_swap] at this; grind
    · have := hT.2 f g wb wa wc hf hg hb ha hc (by rw [dval_swap, h0]; grind)
        (by rw [d1val_swap]; grind)
      rw [dval_swap] at this; grind

/-! ## The development is affine on a face -/

/-- The determinant of three barycentric weight triples (second and third coordinates). -/
def bdet (wa wb wc : Wt) : Rat :=
  (wb.2.1 - wa.2.1) * (wc.2.2 - wa.2.2) - (wb.2.2 - wa.2.2) * (wc.2.1 - wa.2.1)

theorem dval_self (T : Nat → Triangle Rat) (f : Nat) (wa wb wc : Wt) (ha : Bary wa) (hb : Bary wb)
    (hc : Bary wc) : Dval T f f wa wb wc = bdet wa wb wc * orient (T f).a (T f).b (T f).c := by
  obtain ⟨a1, a2, a3⟩ := wa
  obtain ⟨b1, b2, b3⟩ := wb
  obtain ⟨c1, c2, c3⟩ := wc
  unfold Bary at ha hb hc
  simp only at ha hb hc
  have e1 : a1 = 1 - a2 - a3 := by grind
  have e2 : b1 = 1 - b2 - b3 := by grind
  have e3 : c1 = 1 - c2 - c3 := by grind
  subst e1 e2 e3
  unfold Dval bdet carry combination det sub orient
  simp only
  grind

/-! ## Certificates -/

/-- **A first-order separating certificate** (AMB Definition 7.1, types (s), (r)): the line
`(wa, wb)` carried by `f`; every corner of `g` compares of type (s)/(r) with sign `s`; every
corner of `f` lies weakly on the other side in the layout. -/
def Cert (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (f g : Nat) (wa wb : Wt)
    (s ds dr : Rat) : Prop :=
  (∀ w ∈ U3, CompOK Lay V f g wa wb w s ds dr) ∧ (∀ w ∈ U3, s * Dval Lay f f wa wb w ≤ 0)

theorem bary_U3 (w : Wt) (hw : w ∈ U3) : Bary w := by
  simp only [U3, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · show (1:Rat) + 0 + 0 = 1; rw [Rat.add_zero, Rat.add_zero]
  · show (0:Rat) + 1 + 0 = 1; rw [Rat.add_zero, Rat.zero_add]
  · show (0:Rat) + 0 + 1 = 1; rw [Rat.add_zero, Rat.zero_add]

/-- **A certificate gives disjoint developed interiors** (AMB §7.2, via Corollary T). -/
theorem cert_disjoint (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Wt → Prop) (C Γ : Rat) (hT : CorTF F X Lay V Adm C Γ) (f g : Nat) (hf : f < F) (hg : g < F)
    (wa wb : Wt) (hBa : Bary wa) (hBb : Bary wb) (hAa : Adm wa) (hAb : Adm wb)
    (hAU : ∀ w ∈ U3, Adm w) (s ds dr : Rat) (hs : s = 1 ∨ s = -1) (hC : C < ds) (hΓ : Γ < dr)
    (hXf : Counterclockwise (X f)) (hLf : Counterclockwise (Lay f))
    (h : Cert Lay V f g wa wb s ds dr) : InteriorsDisjoint (X f) (X g) := by
  intro p ⟨hpf, hpg⟩
  -- corners of `g`: strictly on the `s` side
  have hg3 : ∀ w ∈ U3, 0 < s * orient (carry (X f) wa) (carry (X f) wb) (carry (X g) w) := by
    intro w hw
    have := compOK_transfer F X Lay V Adm C Γ hT f g hf hg wa wb w hAa hAb (hAU w hw) s ds dr hs hC hΓ
      (h.1 w hw)
    rwa [dval_orient] at this
  -- corners of `f`: weakly on the other side
  have hf3 : ∀ w ∈ U3, s * orient (carry (X f) wa) (carry (X f) wb) (carry (X f) w) ≤ 0 := by
    intro w hw
    have hL := h.2 w hw
    rw [dval_self Lay f wa wb w hBa hBb (bary_U3 w hw)] at hL
    rw [← dval_orient, dval_self X f wa wb w hBa hBb (bary_U3 w hw)]
    unfold Counterclockwise at hXf hLf
    have hb : s * bdet wa wb w ≤ 0 := by
      apply Classical.byContradiction
      intro hn
      have : 0 < (s * bdet wa wb w) * orient (Lay f).a (Lay f).b (Lay f).c := Rat.mul_pos (by grind) hLf
      grind
    have : 0 ≤ (-(s * bdet wa wb w)) * orient (X f).a (X f).b (X f).c :=
      Rat.mul_nonneg (by grind) (by grind)
    grind
  have ca := carry_e0 (X g)
  have cb := carry_e1 (X g)
  have cc := carry_e2 (X g)
  have fa := carry_e0 (X f)
  have fb := carry_e1 (X f)
  have fc := carry_e2 (X f)
  have m0 : e0 ∈ U3 := List.mem_cons_self
  have m1 : e1 ∈ U3 := (List.mem_cons_of_mem _ List.mem_cons_self)
  have m2 : e2 ∈ U3 := (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨α, β, γ, hα, hβ, hγ, hs1, hpe⟩ := hpg
  obtain ⟨α', β', γ', hα', hβ', hγ', hs1', hpe'⟩ := hpf
  have g1 := hg3 e0 m0
  have g2 := hg3 e1 m1
  have g3 := hg3 e2 m2
  have f1 := hf3 e0 m0
  have f2 := hf3 e1 m1
  have f3 := hf3 e2 m2
  rw [ca] at g1; rw [cb] at g2; rw [cc] at g3
  rw [fa] at f1; rw [fb] at f2; rw [fc] at f3
  have og := orient_combination (carry (X f) wa) (carry (X f) wb) (X g) α β γ hs1
  have of := orient_combination (carry (X f) wa) (carry (X f) wb) (X f) α' β' γ' hs1'
  rw [← hpe] at og
  rw [← hpe'] at of
  have p1 := Rat.mul_pos hα g1
  have p2 := Rat.mul_pos hβ g2
  have p3 := Rat.mul_pos hγ g3
  have q1 : 0 ≤ α' * (-(s * orient (carry (X f) wa) (carry (X f) wb) (X f).a)) :=
    Rat.mul_nonneg (by grind) (by grind)
  have q2 : 0 ≤ β' * (-(s * orient (carry (X f) wa) (carry (X f) wb) (X f).b)) :=
    Rat.mul_nonneg (by grind) (by grind)
  have q3 : 0 ≤ γ' * (-(s * orient (carry (X f) wa) (carry (X f) wb) (X f).c)) :=
    Rat.mul_nonneg (by grind) (by grind)
  have hpos : 0 < s * orient (carry (X f) wa) (carry (X f) wb) p := by rw [og]; grind
  have hneg : s * orient (carry (X f) wa) (carry (X f) wb) p ≤ 0 := by rw [of]; grind
  grind

/-! ## Rejections and the separating-axis converse -/

/-- The parallel to the edge `u v` through `w`: the point `w + v − u` (weights). -/
def parW (wu wv ww : Wt) : Wt :=
  (ww.1 + wv.1 - wu.1, ww.2.1 + wv.2.1 - wu.2.1, ww.2.2 + wv.2.2 - wu.2.2)

/-- The three oriented edges `(u, v)` of a face with the third corner `w`. -/
def edges3 : List (Wt × Wt × Wt) := [(e0, e1, e2), (e1, e2, e0), (e2, e0, e1)]

/-- Both candidate lines of the edge `uvw` of `f` fail, with a corner of `g` of type (s)/(r)
on `f`'s side: the edge line (sign `+1`: `f` is counterclockwise, on the left) and the parallel
through the third corner (sign `−1`). -/
def CandFail (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (f g : Nat) (uvw : Wt × Wt × Wt)
    (ds dr : Rat) : Prop :=
  (∃ w ∈ U3, CompOK Lay V f g uvw.1 uvw.2.1 w 1 ds dr) ∧
  (∃ w ∈ U3, CompOK Lay V f g uvw.2.2 (parW uvw.1 uvw.2.1 uvw.2.2) w (-1) ds dr)

/-- **A first-order rejection** (AMB Definition 7.1): all twelve candidates fail. -/
def Rejection (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (f g : Nat) (ds dr : Rat) : Prop :=
  ∀ uvw ∈ edges3, CandFail Lay V f g uvw ds dr ∧ CandFail Lay V g f uvw ds dr

/-- No weak separation by the two candidate lines of the edge `u v` (third corner `w`) of a
triangle against the triangle `t`. -/
def EdgeFails (t : Triangle Rat) (u v w : Point Rat) : Prop :=
  (∃ c ∈ corners3 t, 0 < orient u v c) ∧ (∃ c ∈ corners3 t, orient u v c < orient u v w)

/-- None of the twelve candidates separates `s` and `t` weakly. -/
def AllFail (s t : Triangle Rat) : Prop :=
  EdgeFails t s.a s.b s.c ∧ EdgeFails t s.b s.c s.a ∧ EdgeFails t s.c s.a s.b ∧
  EdgeFails s t.a t.b t.c ∧ EdgeFails s t.b t.c t.a ∧ EdgeFails s t.c t.a t.b

/-- **Separating-axis converse for triangles (named hypothesis; pure plane geometry).** -/
def TriSAT : Prop :=
  ∀ s t : Triangle Rat, Counterclockwise s → Counterclockwise t → AllFail s t →
    ∃ p, Interior s p ∧ Interior t p

theorem dval_par (X : Nat → Triangle Rat) (f g : Nat) (wu wv ww wc : Wt) :
    Dval X f g ww (parW wu wv ww) wc =
      orient (carry (X f) wu) (carry (X f) wv) (carry (X g) wc) -
        orient (carry (X f) wu) (carry (X f) wv) (carry (X f) ww) := by
  unfold Dval carry parW combination det sub orient; simp only; grind

/-- One edge of `f`: the Lay-level failure transfers to the development. -/
theorem candFail_X (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Wt → Prop) (C Γ : Rat) (hT : CorTF F X Lay V Adm C Γ) (f g : Nat) (hf : f < F) (hg : g < F)
    (hAU : ∀ w ∈ U3, Adm w) (u v w : Wt) (hu : Adm u) (hv : Adm v) (hw : Adm w)
    (hp : Adm (parW u v w)) (ds dr : Rat) (hC : C < ds) (hΓ : Γ < dr)
    (h : CandFail Lay V f g (u, v, w) ds dr) :
    EdgeFails (X g) (carry (X f) u) (carry (X f) v) (carry (X f) w) := by
  obtain ⟨⟨c, hc, h1⟩, ⟨c', hc', h2⟩⟩ := h
  refine ⟨⟨carry (X g) c, carry_mem _ c hc, ?_⟩, ⟨carry (X g) c', carry_mem _ c' hc', ?_⟩⟩
  · have := compOK_transfer F X Lay V Adm C Γ hT f g hf hg u v c hu hv (hAU c hc) 1 ds dr
      (Or.inl rfl) hC hΓ h1
    rw [dval_orient] at this; grind
  · have := compOK_transfer F X Lay V Adm C Γ hT f g hf hg w (parW u v w) c' hw hp (hAU c' hc') (-1)
      ds dr (Or.inr rfl) hC hΓ h2
    rw [dval_par] at this; grind

/-- The six extra weights used by the parallel candidates. -/
def P3 : List Wt := [parW e0 e1 e2, parW e1 e2 e0, parW e2 e0 e1]

/-- **A rejection gives a common developed interior point** (AMB §7.2, via Corollary T and
the separating-axis converse). -/
theorem rej_overlap (F : Nat) (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Wt → Prop) (C Γ : Rat) (hT : CorTF F X Lay V Adm C Γ) (f g : Nat) (hf : f < F) (hg : g < F)
    (hfg : f ≠ g) (hAU : ∀ w ∈ U3, Adm w) (hAP : ∀ w ∈ P3, Adm w) (ds dr : Rat) (hC : C < ds)
    (hΓ : Γ < dr) (hXf : Counterclockwise (X f)) (hXg : Counterclockwise (X g)) (hSAT : TriSAT)
    (h : Rejection Lay V f g ds dr) : OverlapWitness F X := by
  have m0 : e0 ∈ U3 := List.mem_cons_self
  have m1 : e1 ∈ U3 := (List.mem_cons_of_mem _ List.mem_cons_self)
  have m2 : e2 ∈ U3 := (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have p0 : parW e0 e1 e2 ∈ P3 := List.mem_cons_self
  have p1 : parW e1 e2 e0 ∈ P3 := (List.mem_cons_of_mem _ List.mem_cons_self)
  have p2 : parW e2 e0 e1 ∈ P3 := (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have r0 := h (e0, e1, e2) List.mem_cons_self
  have r1 := h (e1, e2, e0) (List.mem_cons_of_mem _ List.mem_cons_self)
  have r2 := h (e2, e0, e1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have a0 := candFail_X F X Lay V Adm C Γ hT f g hf hg hAU e0 e1 e2 (hAU _ m0) (hAU _ m1) (hAU _ m2)
    (hAP _ p0) ds dr hC hΓ r0.1
  have a1 := candFail_X F X Lay V Adm C Γ hT f g hf hg hAU e1 e2 e0 (hAU _ m1) (hAU _ m2) (hAU _ m0)
    (hAP _ p1) ds dr hC hΓ r1.1
  have a2 := candFail_X F X Lay V Adm C Γ hT f g hf hg hAU e2 e0 e1 (hAU _ m2) (hAU _ m0) (hAU _ m1)
    (hAP _ p2) ds dr hC hΓ r2.1
  have b0 := candFail_X F X Lay V Adm C Γ hT g f hg hf hAU e0 e1 e2 (hAU _ m0) (hAU _ m1) (hAU _ m2)
    (hAP _ p0) ds dr hC hΓ r0.2
  have b1 := candFail_X F X Lay V Adm C Γ hT g f hg hf hAU e1 e2 e0 (hAU _ m1) (hAU _ m2) (hAU _ m0)
    (hAP _ p1) ds dr hC hΓ r1.2
  have b2 := candFail_X F X Lay V Adm C Γ hT g f hg hf hAU e2 e0 e1 (hAU _ m2) (hAU _ m0) (hAU _ m1)
    (hAP _ p2) ds dr hC hΓ r2.2
  simp only [carry_e0, carry_e1, carry_e2] at a0 a1 a2 b0 b1 b2
  obtain ⟨p, hp1, hp2⟩ := hSAT (X f) (X g) hXf hXg ⟨a0, a1, a2, b0, b1, b2⟩
  exact ⟨f, g, p, hf, hg, hfg, hp1, hp2⟩

/-- **A rejected pair makes `MaskAdapter.check` reject** (TT's `mask_check_false_of_overlap`). -/
theorem rej_check_false (m : MaskAdapter.Mesh) (mask : List Bool) (X Lay : Nat → Triangle Rat)
    (hu : MaskUnfolding m mask X) (V : Nat → Fin 3 → Point Rat) (Adm : Wt → Prop) (C Γ : Rat)
    (hT : CorTF m.faces.length X Lay V Adm C Γ) (f g : Nat) (hf : f < m.faces.length)
    (hg : g < m.faces.length) (hfg : f ≠ g) (hAU : ∀ w ∈ U3, Adm w) (hAP : ∀ w ∈ P3, Adm w)
    (ds dr : Rat) (hC : C < ds) (hΓ : Γ < dr) (hXf : Counterclockwise (X f))
    (hXg : Counterclockwise (X g)) (hSAT : TriSAT) (h : Rejection Lay V f g ds dr) :
    MaskAdapter.check m mask = false :=
  mask_check_false_of_overlap m mask X hu
    (rej_overlap _ X Lay V Adm C Γ hT f g hf hg hfg hAU hAP ds dr hC hΓ hXf hXg hSAT h)

end ConvexUnfolding.SectionI.Fib.FwdK
