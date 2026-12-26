module

public import ConvexUnfolding.Input.GeometricDataValidity

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Lemma V5 in Lean: strict supports and link cycles give exactly the hull

Module `ConvexUnfolding.Nets.Validation.StrictHull`.

**What is proved.** `hullFacets_of_certificate`: if a point list `vs` and a face list `fs`
satisfy `HullCertificate vs fs`, namely

* `4 ≤ vs.length`,
* `fs` is strictly lexicographic (`FacetOrder.Lex`),
* every listed face has sorted in-range labels and *strict support*: every other vertex lies
  strictly on one side of its plane (`StrictTri`, stated with the exact triple product), and
* every vertex `a` has a *link cycle*: at least three distinct neighbours `b_0 … b_{k-1}`
  (not `a`) with every consecutive triangle `a b_m b_{m+1}` (cyclically, sorted) listed,

then the unchanged literal hull scan returns exactly `fs`: `hullFacets vs = some fs`.
Consequently (`meshFromData_of_certificate`) the unchanged `meshFromData` succeeds on every
record whose points/labels carry a certificate and whose areas satisfy `InputAreas`.

**Proof route (differs from the prose).** [FHT] Lemma V5 argues through connectivity of the
facet graph of a polytope. Here completeness is algebraic and local: for a supporting triple
`g` with outward normal `n` through vertex `a`, (i) the *vertex lemma* (`vertex_core`): the
cyclic sum of `det(v̂_m, v̂_{m+1}, w)` over the link cycle of `a`, normalised to `n·v̂ = -1`,
is termwise positive yet telescopes to zero, so some link neighbour `b` lies on the plane;
(ii) the *edge lemma* (`edge_core`, a four-vector Cramer identity): one of the two cycle faces
at the edge `ab` lies in the plane; (iii) strict support of that face forces `g` to be it.
Consistent orientation along a cycle is derived (`cycle_orientation`), not assumed.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.RationalArea ConvexUnfolding.BinaryTarget

/-! ## 1. Determinant algebra over `Rat` -/

/-- The triple product `det(A,B,C) = (A × B) · C`. -/
def det3 (A B C : Q3) : Rat := dot3 (cross3 A B) C

/-- Orientation of the fourth point against the oriented triangle `(p,q,r)`. -/
def orient (p q r x : Q3) : Rat := det3 (sub3 q p) (sub3 r p) (sub3 x p)

/-- Orientation by vertex indices of a point list. -/
def ori (vs : List Q3) (a b c x : Nat) : Rat :=
  orient (pointAt vs a) (pointAt vs b) (pointAt vs c) (pointAt vs x)

theorem orient_swap12 (p q r x : Q3) : orient q p r x = -orient p q r x := by
  unfold orient det3 dot3 cross3 sub3; grind

theorem orient_swap23 (p q r x : Q3) : orient p r q x = -orient p q r x := by
  unfold orient det3 dot3 cross3 sub3; grind

theorem orient_cycle (p q r x : Q3) : orient p r x q = orient p q r x := by
  unfold orient det3 dot3 cross3 sub3; grind

theorem orient_at_p (p q r : Q3) : orient p q r p = 0 := by
  unfold orient det3 dot3 cross3 sub3; grind

theorem orient_at_q (p q r : Q3) : orient p q r q = 0 := by
  unfold orient det3 dot3 cross3 sub3; grind

theorem orient_at_r (p q r : Q3) : orient p q r r = 0 := by
  unfold orient det3 dot3 cross3 sub3; grind

/-- Three vectors in the kernel of a nonzero functional have zero triple product. -/
theorem det3_coplanar (A B C m y : Q3) (hy : dot3 m y ≠ 0)
    (hA : dot3 m A = 0) (hB : dot3 m B = 0) (hC : dot3 m C = 0) : det3 A B C = 0 := by
  have hx : det3 A B C * m.x = dot3 m A * (cross3 B C).x + dot3 m B * (cross3 C A).x +
      dot3 m C * (cross3 A B).x := by unfold det3 dot3 cross3; grind
  have hy' : det3 A B C * m.y = dot3 m A * (cross3 B C).y + dot3 m B * (cross3 C A).y +
      dot3 m C * (cross3 A B).y := by unfold det3 dot3 cross3; grind
  have hz : det3 A B C * m.z = dot3 m A * (cross3 B C).z + dot3 m B * (cross3 C A).z +
      dot3 m C * (cross3 A B).z := by unfold det3 dot3 cross3; grind
  rw [hA,hB,hC] at hx hy' hz
  have hsum : det3 A B C * dot3 m y = (det3 A B C * m.x) * y.x + (det3 A B C * m.y) * y.y +
      (det3 A B C * m.z) * y.z := by unfold dot3; grind
  rw [hx,hy',hz] at hsum
  have h0 : det3 A B C * dot3 m y = 0 := by rw [hsum]; grind
  grind

/-- Four vectors in space are dependent (Cramer). -/
theorem cramer4 (e v1 w v2 n : Q3) :
    dot3 n e * det3 v1 w v2 - dot3 n v1 * det3 e w v2 + dot3 n w * det3 e v1 v2 -
      dot3 n v2 * det3 e v1 w = 0 := by
  unfold det3 dot3 cross3; grind

theorem det3_scale (a b : Rat) (A B C : Q3) :
    det3 (scale3 a A) (scale3 b B) C = a * b * det3 A B C := by
  unfold det3 dot3 cross3 scale3; grind

theorem dot3_scale (a : Rat) (n A : Q3) : dot3 n (scale3 a A) = a * dot3 n A := by
  unfold dot3 scale3; grind

theorem dot3_scale_left (a : Rat) (n A : Q3) : dot3 (scale3 a n) A = a * dot3 n A := by
  unfold dot3 scale3; grind

theorem dot3_sub (n A B : Q3) : dot3 n (sub3 A B) = dot3 n A - dot3 n B := by
  unfold dot3 sub3; grind

theorem det3_expand (v0 vm vm' w : Q3) :
    det3 vm vm' w = det3 v0 (sub3 vm' v0) w - det3 v0 (sub3 vm v0) w +
      det3 (sub3 vm v0) (sub3 vm' v0) w := by
  unfold det3 dot3 cross3 sub3; grind

/-! ## 2. Finite sums over `0..k-1` and the cyclic successor -/

/-- `rsum k f = f 0 + ... + f (k-1)`. -/
def rsum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | k+1, f => rsum k f + f k

/-- Cyclic successor on positions `0..k-1`. -/
def nxt (k m : Nat) : Nat := if m+1<k then m+1 else 0

theorem rsum_congr (k : Nat) (f g : Nat → Rat) (h : ∀ m, m<k → f m = g m) :
    rsum k f = rsum k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rsum]
    rw [ih (fun m hm => h m (by omega)), h k (by omega)]

theorem rsum_pos (k : Nat) (f : Nat → Rat) (hk : 0<k) (h : ∀ m, m<k → 0<f m) : 0<rsum k f := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [rsum]
    have hk' := h k (by omega)
    by_cases h0 : k=0
    · subst h0; simp only [rsum]; grind
    · have := ih (by omega) (fun m hm => h m (by omega)); grind

theorem rsum_shift (k : Nat) (g : Nat → Rat) :
    rsum k (fun m => g (m+1) - g m) = g k - g 0 := by
  induction k with
  | zero => simp only [rsum]; grind
  | succ k ih => simp only [rsum]; rw [ih]; grind

theorem rsum_tele (k : Nat) (g : Nat → Rat) (hk : 0<k) :
    rsum k (fun m => g (nxt k m) - g m) = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  simp only [rsum]
  have h1 : rsum j (fun m => g (nxt (j+1) m) - g m) = rsum j (fun m => g (m+1) - g m) :=
    rsum_congr j _ _ (fun m hm => by
      have : nxt (j+1) m = m+1 := by unfold nxt; split <;> omega
      rw [this])
  rw [h1,rsum_shift]
  have h2 : nxt (j+1) j = 0 := by unfold nxt; split <;> omega
  rw [h2]; grind

theorem nxt_lt (k m : Nat) (hk : 0<k) : nxt k m<k := by
  unfold nxt; split <;> omega

/-! ## 3. The abstract vertex and edge lemmas -/

/-- **Vertex lemma (algebraic core).** A cyclic sequence of vectors `v 0, …, v (k-1)` with
consistently oriented consecutive pairs (`0 < s·det(v m, v (m+1), w)`) cannot lie in an open
half-space `n·v < 0` whose boundary contains `w`. Proof: normalise to `n·v̂ = -1`; the cyclic
sum of `det(v̂ m, v̂ (m+1), w)` is positive termwise but telescopes to zero. -/
theorem vertex_core (k : Nat) (hk : 0<k) (v : Nat → Q3) (n w : Q3) (s : Rat)
    (hneg : ∀ m, m<k → dot3 n (v m)<0) (hw : dot3 n w = 0)
    (hpos : ∀ m, m<k → 0<s * det3 (v m) (v (nxt k m)) w) : False := by
  let lam : Nat → Rat := fun m => -dot3 n (v m)
  let vh : Nat → Q3 := fun m => scale3 (1/lam m) (v m)
  have hlam : ∀ m, m<k → 0<lam m := fun m hm => by have := hneg m hm; simp only [lam]; grind
  have hvh : ∀ m, m<k → dot3 n (vh m) = -1 := by
    intro m hm
    simp only [vh,dot3_scale]
    have := hlam m hm
    simp only [lam] at this ⊢
    have hne : dot3 n (v m) ≠ 0 := by grind
    grind
  have hterm : ∀ m, m<k → 0<s * det3 (vh m) (vh (nxt k m)) w := by
    intro m hm
    simp only [vh,det3_scale]
    have h1 := hlam m hm
    have h2 := hlam (nxt k m) (nxt_lt k m hk)
    have h3 := hpos m hm
    have q1 : 0<1/lam m := by
      have : (1:Rat)/lam m = (lam m)⁻¹ := by grind
      rw [this]; exact Rat.inv_pos.mpr h1
    have q2 : 0<1/lam (nxt k m) := by
      have : (1:Rat)/lam (nxt k m) = (lam (nxt k m))⁻¹ := by grind
      rw [this]; exact Rat.inv_pos.mpr h2
    have := Rat.mul_pos (Rat.mul_pos q1 q2) h3
    grind
  have hsum_pos := rsum_pos k _ hk hterm
  have hn : dot3 n (v 0) ≠ 0 := by have := hneg 0 hk; grind
  let g : Nat → Rat := fun m => s * det3 (vh 0) (sub3 (vh m) (vh 0)) w
  have hsum_zero : rsum k (fun m => s * det3 (vh m) (vh (nxt k m)) w) =
      rsum k (fun m => g (nxt k m) - g m) := by
    apply rsum_congr
    intro m hm
    rw [det3_expand (vh 0) (vh m) (vh (nxt k m)) w]
    have hcop : det3 (sub3 (vh m) (vh 0)) (sub3 (vh (nxt k m)) (vh 0)) w = 0 := by
      apply det3_coplanar _ _ _ n (v 0) hn
      · rw [dot3_sub,hvh m hm,hvh 0 hk]; grind
      · rw [dot3_sub,hvh _ (nxt_lt k m hk),hvh 0 hk]; grind
      · exact hw
    rw [hcop]; simp only [g]; grind
  rw [hsum_zero,rsum_tele k g hk] at hsum_pos
  grind

/-- **Edge lemma (algebraic core).** If `e` and `w` lie on the plane `n·x = 0`, the two faces at
the edge `e` (third vertices `v1`, `v2`) are consistently oriented and `w` is strictly inside
both, then `v1` and `v2` cannot both be strictly below the plane. -/
theorem edge_core (e v1 v2 w n : Q3) (s : Rat) (he : dot3 n e = 0) (hw : dot3 n w = 0)
    (h1 : dot3 n v1<0) (h2 : dot3 n v2<0)
    (hp1 : 0<s * det3 v1 e w) (hp2 : 0<s * det3 e v2 w) : False := by
  have hc := cramer4 e v1 w v2 n
  rw [he,hw] at hc
  have a1 : det3 e w v2 = -det3 e v2 w := by unfold det3 dot3 cross3; grind
  have a2 : det3 e v1 w = -det3 v1 e w := by unfold det3 dot3 cross3; grind
  rw [a1,a2] at hc
  have q1 := Rat.mul_pos (show 0 < -dot3 n v1 by grind) hp2
  have q2 := Rat.mul_pos (show 0 < -dot3 n v2 by grind) hp1
  have hz : dot3 n v1 * det3 e v2 w + dot3 n v2 * det3 v1 e w = 0 := by grind
  have hz' : -dot3 n v1 * (s * det3 e v2 w) + -dot3 n v2 * (s * det3 v1 e w) =
      -(s * (dot3 n v1 * det3 e v2 w + dot3 n v2 * det3 v1 e w)) := by grind
  rw [hz] at hz'
  grind


/-! ## 4. Order-free strict support, sorted triples, link cycles -/

/-- The plane through the vertices `a b c` has every other vertex strictly on one side. -/
def StrictTri (vs : List Q3) (a b c : Nat) : Prop :=
  (∀ x, x<vs.length → x≠a → x≠b → x≠c → 0<ori vs a b c x) ∨
  (∀ x, x<vs.length → x≠a → x≠b → x≠c → ori vs a b c x<0)

theorem strictTri_swap12 {vs : List Q3} {a b c : Nat} (h : StrictTri vs a b c) :
    StrictTri vs b a c := by
  unfold StrictTri ori at *
  rcases h with h | h
  · right; intro x hx h1 h2 h3; rw [orient_swap12]; have := h x hx h2 h1 h3; grind
  · left; intro x hx h1 h2 h3; rw [orient_swap12]; have := h x hx h2 h1 h3; grind

theorem strictTri_swap23 {vs : List Q3} {a b c : Nat} (h : StrictTri vs a b c) :
    StrictTri vs a c b := by
  unfold StrictTri ori at *
  rcases h with h | h
  · right; intro x hx h1 h2 h3; rw [orient_swap23]; have := h x hx h1 h3 h2; grind
  · left; intro x hx h1 h2 h3; rw [orient_swap23]; have := h x hx h1 h3 h2; grind

theorem strictTri_cycle {vs : List Q3} {a b c : Nat} (h : StrictTri vs a b c) :
    StrictTri vs b c a := strictTri_swap23 (strictTri_swap12 h)

/-- The sorted label triple of three indices. -/
def sort3 (a b c : Nat) : FacetLabel :=
  if a≤b then (if b≤c then ⟨a,b,c⟩ else if a≤c then ⟨a,c,b⟩ else ⟨c,a,b⟩)
  else (if a≤c then ⟨b,a,c⟩ else if b≤c then ⟨b,c,a⟩ else ⟨c,b,a⟩)

theorem strictTri_of_sort3 {vs : List Q3} {a b c : Nat}
    (h : StrictTri vs (sort3 a b c).a (sort3 a b c).b (sort3 a b c).c) : StrictTri vs a b c := by
  unfold sort3 at h
  by_cases h1 : a≤b <;> by_cases h2 : b≤c <;> by_cases h3 : a≤c <;>
    simp only [h1,h2,h3,↓reduceIte] at h
  all_goals first
    | exact h
    | exact strictTri_swap23 h
    | exact strictTri_swap12 h
    | exact strictTri_cycle (strictTri_cycle h)
    | exact strictTri_cycle h
    | exact strictTri_cycle (strictTri_cycle (strictTri_swap12 h))

theorem sort3_mem (a b c i : Nat) :
    (i=(sort3 a b c).a ∨ i=(sort3 a b c).b ∨ i=(sort3 a b c).c) ↔ (i=a ∨ i=b ∨ i=c) := by
  unfold sort3
  by_cases h1 : a≤b <;> by_cases h2 : b≤c <;> by_cases h3 : a≤c <;>
    simp only [h1,h2,h3,↓reduceIte] <;> omega

theorem sort3_eq (a b c i j k : Nat) (hij : i<j) (hjk : j<k)
    (hi : i=a ∨ i=b ∨ i=c) (hj : j=a ∨ j=b ∨ j=c) (hk : k=a ∨ k=b ∨ k=c) :
    sort3 a b c=⟨i,j,k⟩ := by
  unfold sort3
  by_cases h1 : a≤b <;> by_cases h2 : b≤c <;> by_cases h3 : a≤c <;>
    simp only [h1,h2,h3,↓reduceIte,FacetLabel.mk.injEq] <;> omega

/-- A link cycle of the vertex `a`: at least three distinct neighbours `b_0, …, b_{k-1}`, not
`a`, such that every consecutive triangle `a b_m b_{m+1}` (cyclically) is a listed face. -/
def LinkCycle (fs : List FacetLabel) (a : Nat) (cyc : List Nat) : Prop :=
  3≤cyc.length ∧ cyc.Nodup ∧ a∉cyc ∧
    ∀ m, m<cyc.length → sort3 a (cyc.getD m 0) (cyc.getD (nxt cyc.length m) 0)∈fs

/-- A listed face: sorted in-range labels and strict support. -/
def FaceOK (vs : List Q3) (f : FacetLabel) : Prop :=
  f.a<f.b ∧ f.b<f.c ∧ f.c<vs.length ∧ StrictTri vs f.a f.b f.c

/-- **Hull certificate** (the hypotheses of Lemma V5 in checkable form): at least four
points, a strictly lexicographic face list, every listed face strictly supporting, and a
link cycle at every vertex. -/
def HullCertificate (vs : List Q3) (fs : List FacetLabel) : Prop :=
  4≤vs.length ∧ fs.Pairwise FacetOrder.Lex ∧ (∀ f, f∈fs → FaceOK vs f) ∧
    ∀ a, a<vs.length → ∃ cyc, LinkCycle fs a cyc

theorem getD_mem_of_lt (l : List Nat) (m : Nat) (h : m<l.length) : l.getD m 0∈l := by
  rw [←List.getElem_eq_getD (h:=h)]; exact List.getElem_mem h

theorem getD_ne_of_ne (l : List Nat) (hl : l.Nodup) (m m' : Nat) (h : m<l.length)
    (h' : m'<l.length) (hne : m≠m') : l.getD m 0≠l.getD m' 0 := by
  intro he; exact hne ((List.Nodup.getD_inj h h' hl).mp he)

/-- The data of one cycle triangle. -/
theorem cycle_face {vs : List Q3} {fs : List FacetLabel} (hf : ∀ f, f∈fs → FaceOK vs f)
    {a : Nat} {cyc : List Nat} (hc : LinkCycle fs a cyc) (m : Nat) (hm : m<cyc.length) :
    StrictTri vs a (cyc.getD m 0) (cyc.getD (nxt cyc.length m) 0) ∧ a<vs.length ∧
      cyc.getD m 0<vs.length ∧ cyc.getD (nxt cyc.length m) 0<vs.length ∧
      a≠cyc.getD m 0 ∧ a≠cyc.getD (nxt cyc.length m) 0 ∧
      cyc.getD m 0≠cyc.getD (nxt cyc.length m) 0 := by
  obtain ⟨hk,hnd,ha,hmem⟩ := hc
  have hfm := hmem m hm
  obtain ⟨h1,h2,h3,hst⟩ := hf _ hfm
  have hn : nxt cyc.length m<cyc.length := nxt_lt _ _ (by omega)
  have e1 := (sort3_mem a (cyc.getD m 0) (cyc.getD (nxt cyc.length m) 0) a).mpr (Or.inl rfl)
  have e2 := (sort3_mem a (cyc.getD m 0) (cyc.getD (nxt cyc.length m) 0) (cyc.getD m 0)).mpr
    (Or.inr (Or.inl rfl))
  have e3 := (sort3_mem a (cyc.getD m 0) (cyc.getD (nxt cyc.length m) 0)
    (cyc.getD (nxt cyc.length m) 0)).mpr (Or.inr (Or.inr rfl))
  have hne : m≠nxt cyc.length m := by unfold nxt; split <;> omega
  refine ⟨strictTri_of_sort3 hst,by omega,by omega,by omega,?_,?_,
    getD_ne_of_ne _ hnd _ _ hm hn hne⟩
  · intro h; exact ha (h ▸ getD_mem_of_lt _ _ hm)
  · intro h; exact ha (h ▸ getD_mem_of_lt _ _ hn)

/-- Consistent orientation around a link cycle. -/
theorem cycle_orientation {vs : List Q3} {fs : List FacetLabel} (hf : ∀ f, f∈fs → FaceOK vs f)
    {a : Nat} {cyc : List Nat} (hc : LinkCycle fs a cyc) :
    ∃ s : Rat, (s=1 ∨ s=-1) ∧ ∀ m, m<cyc.length → ∀ x, x<vs.length → x≠a →
      x≠cyc.getD m 0 → x≠cyc.getD (nxt cyc.length m) 0 →
      0<s * ori vs a (cyc.getD m 0) (cyc.getD (nxt cyc.length m) 0) x := by
  have hk : 3≤cyc.length := hc.1
  have hnd : cyc.Nodup := hc.2.1
  have h0 := (cycle_face hf hc 0 (by omega)).1
  rcases h0 with h0 | h0
  · refine ⟨1,Or.inl rfl,?_⟩
    intro m hm
    induction m with
    | zero => intro x hx h1 h2 h3; have := h0 x hx h1 h2 h3; grind
    | succ m ih =>
      have ih := ih (by omega)
      have hnm : nxt cyc.length m=m+1 := by unfold nxt; split <;> omega
      have hn2 := nxt_lt cyc.length (m+1) (by omega)
      have hd1 : nxt cyc.length (m+1)≠m := by unfold nxt; split <;> omega
      have hd2 : nxt cyc.length (m+1)≠m+1 := by unfold nxt; split <;> omega
      obtain ⟨hst,ha,_,hy,_,hay,_⟩ := cycle_face hf hc (m+1) hm
      have hx' := ih (cyc.getD (nxt cyc.length (m+1)) 0) hy (Ne.symm hay)
        (getD_ne_of_ne _ hnd _ _ hn2 (by omega) hd1)
        (by rw [hnm]; exact getD_ne_of_ne _ hnd _ _ hn2 hm hd2)
      rw [hnm] at hx'
      have hcm : cyc.getD m 0<vs.length := (cycle_face hf hc m (by omega)).2.2.1
      have ham : a≠cyc.getD m 0 := (cycle_face hf hc m (by omega)).2.2.2.2.1
      have hcy : ori vs a (cyc.getD (m+1) 0) (cyc.getD (nxt cyc.length (m+1)) 0) (cyc.getD m 0) =
          ori vs a (cyc.getD m 0) (cyc.getD (m+1) 0) (cyc.getD (nxt cyc.length (m+1)) 0) := by
        unfold ori; exact orient_cycle _ _ _ _
      rcases hst with hst | hst
      · intro x hx h1 h2 h3; have := hst x hx h1 h2 h3; grind
      · exfalso
        have := hst (cyc.getD m 0) hcm (Ne.symm ham)
          (getD_ne_of_ne _ hnd _ _ (by omega) hm (by omega))
          (getD_ne_of_ne _ hnd _ _ (by omega) hn2 (Ne.symm hd1))
        grind
  · refine ⟨-1,Or.inr rfl,?_⟩
    intro m hm
    induction m with
    | zero => intro x hx h1 h2 h3; have := h0 x hx h1 h2 h3; grind
    | succ m ih =>
      have ih := ih (by omega)
      have hnm : nxt cyc.length m=m+1 := by unfold nxt; split <;> omega
      have hn2 := nxt_lt cyc.length (m+1) (by omega)
      have hd1 : nxt cyc.length (m+1)≠m := by unfold nxt; split <;> omega
      have hd2 : nxt cyc.length (m+1)≠m+1 := by unfold nxt; split <;> omega
      obtain ⟨hst,ha,_,hy,_,hay,_⟩ := cycle_face hf hc (m+1) hm
      have hx' := ih (cyc.getD (nxt cyc.length (m+1)) 0) hy (Ne.symm hay)
        (getD_ne_of_ne _ hnd _ _ hn2 (by omega) hd1)
        (by rw [hnm]; exact getD_ne_of_ne _ hnd _ _ hn2 hm hd2)
      rw [hnm] at hx'
      have hcm : cyc.getD m 0<vs.length := (cycle_face hf hc m (by omega)).2.2.1
      have ham : a≠cyc.getD m 0 := (cycle_face hf hc m (by omega)).2.2.2.2.1
      have hcy : ori vs a (cyc.getD (m+1) 0) (cyc.getD (nxt cyc.length (m+1)) 0) (cyc.getD m 0) =
          ori vs a (cyc.getD m 0) (cyc.getD (m+1) 0) (cyc.getD (nxt cyc.length (m+1)) 0) := by
        unfold ori; exact orient_cycle _ _ _ _
      rcases hst with hst | hst
      · exfalso
        have := hst (cyc.getD m 0) hcm (Ne.symm ham)
          (getD_ne_of_ne _ hnd _ _ (by omega) hm (by omega))
          (getD_ne_of_ne _ hnd _ _ (by omega) hn2 (Ne.symm hd1))
        grind
      · intro x hx h1 h2 h3; have := hst x hx h1 h2 h3; grind


/-! ## 5. Completeness: every supporting triple is a listed face -/

theorem on_face_of_plane {vs : List Q3} {a b c : Nat} (hst : StrictTri vs a b c) (nv y : Q3)
    (hy : dot3 nv y≠0) (hb : dot3 nv (sub3 (pointAt vs b) (pointAt vs a))=0)
    (hc : dot3 nv (sub3 (pointAt vs c) (pointAt vs a))=0) (x : Nat) (hx : x<vs.length)
    (hxz : dot3 nv (sub3 (pointAt vs x) (pointAt vs a))=0) : x=a ∨ x=b ∨ x=c := by
  have h0 : ori vs a b c x=0 := det3_coplanar _ _ _ nv y hy hb hc hxz
  by_cases h1 : x=a
  · exact Or.inl h1
  by_cases h2 : x=b
  · exact Or.inr (Or.inl h2)
  by_cases h3 : x=c
  · exact Or.inr (Or.inr h3)
  rcases hst with h | h
  · have := h x hx h1 h2 h3; grind
  · have := h x hx h1 h2 h3; grind

/-- **Completeness (Lemma V5, core).** Under a hull certificate every candidate triple accepted
by the literal `supporting` test is one of the listed faces. -/
theorem supporting_mem_of_certificate {vs : List Q3} {fs : List FacetLabel}
    (hcert : HullCertificate vs fs) (g : FacetLabel) (hg : g∈candidates vs.length)
    (hs : supporting vs g=true) : g∈fs := by
  obtain ⟨_,_,hf,hlink⟩ := hcert
  obtain ⟨hab,hbc,hcn⟩ := (mem_candidates _ g).mp hg
  have hN : sq3 (normal vs g)≠0 := by
    simp only [supporting,Bool.and_eq_true,decide_eq_true_eq] at hs; exact hs.1
  have hsg : (∀ x, x<vs.length → 0≤dot3 (normal vs g) (sub3 (pointAt vs x) (pointAt vs g.a))) ∨
      (∀ x, x<vs.length → dot3 (normal vs g) (sub3 (pointAt vs x) (pointAt vs g.a))≤0) := by
    simp only [supporting,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true,
      signs,List.mem_map] at hs
    rcases hs.2 with h | h
    · left; intro x hx; have := h _ ⟨pointAt vs x,pointAt_mem vs x hx,rfl⟩; simpa using this
    · right; intro x hx; have := h _ ⟨pointAt vs x,pointAt_mem vs x hx,rfl⟩; simpa using this
  obtain ⟨t,ht,hle⟩ : ∃ t : Rat, (t=1 ∨ t=-1) ∧ ∀ x, x<vs.length →
      dot3 (scale3 t (normal vs g)) (sub3 (pointAt vs x) (pointAt vs g.a))≤0 := by
    rcases hsg with h | h
    · exact ⟨-1,Or.inr rfl,fun x hx => by rw [dot3_scale_left]; have := h x hx; grind⟩
    · exact ⟨1,Or.inl rfl,fun x hx => by rw [dot3_scale_left]; have := h x hx; grind⟩
  have hy : dot3 (scale3 t (normal vs g)) (normal vs g)≠0 := by
    rw [dot3_scale_left]; unfold sq3 at hN; rcases ht with rfl | rfl <;> grind
  have hzb : dot3 (scale3 t (normal vs g)) (sub3 (pointAt vs g.b) (pointAt vs g.a))=0 := by
    rw [dot3_scale_left]; unfold normal; rw [cross3_dot_left]; grind
  have hzc : dot3 (scale3 t (normal vs g)) (sub3 (pointAt vs g.c) (pointAt vs g.a))=0 := by
    rw [dot3_scale_left]; unfold normal; rw [cross3_dot_right]; grind
  obtain ⟨cyc,hc⟩ := hlink g.a (by omega)
  obtain ⟨s,_,hor⟩ := cycle_orientation hf hc
  have hk : 3≤cyc.length := hc.1
  have finish : ∀ b c, StrictTri vs g.a b c → sort3 g.a b c∈fs →
      dot3 (scale3 t (normal vs g)) (sub3 (pointAt vs b) (pointAt vs g.a))=0 →
      dot3 (scale3 t (normal vs g)) (sub3 (pointAt vs c) (pointAt vs g.a))=0 → g∈fs := by
    intro b c hst hmem hb hc'
    have e := sort3_eq g.a b c g.a g.b g.c hab hbc (Or.inl rfl)
      (on_face_of_plane hst _ _ hy hb hc' g.b (by omega) hzb)
      (on_face_of_plane hst _ _ hy hb hc' g.c hcn hzc)
    rw [e] at hmem
    cases g
    exact hmem
  have step1 : ∃ m, m<cyc.length ∧
      dot3 (scale3 t (normal vs g)) (sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs g.a))=0 := by
    by_cases hex : ∃ m, m<cyc.length ∧
        dot3 (scale3 t (normal vs g)) (sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs g.a))=0
    · exact hex
    · exfalso
      have hneg : ∀ m, m<cyc.length →
          dot3 (scale3 t (normal vs g)) (sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs g.a))<0 := by
        intro m hm
        have h1 := hle _ (cycle_face hf hc m hm).2.2.1
        have h2 : dot3 (scale3 t (normal vs g)) (sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs g.a))≠0 :=
          fun h => hex ⟨m,hm,h⟩
        grind
      have hjn : g.b∉cyc := by
        intro hj
        obtain ⟨m,hm,hme⟩ := List.mem_iff_getElem.mp hj
        have : cyc.getD m 0=g.b := by rw [←List.getElem_eq_getD (h:=hm)]; exact hme
        exact hex ⟨m,hm,by rw [this]; exact hzb⟩
      apply vertex_core cyc.length (by omega)
        (fun m => sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs g.a)) (scale3 t (normal vs g))
        (sub3 (pointAt vs g.b) (pointAt vs g.a)) s hneg hzb
      intro m hm
      have hn := nxt_lt cyc.length m (by omega)
      exact hor m hm g.b (by omega) (by omega)
        (fun h => hjn (by rw [h]; exact getD_mem_of_lt _ _ hm))
        (fun h => hjn (by rw [h]; exact getD_mem_of_lt _ _ hn))
  obtain ⟨m,hm,hm0⟩ := step1
  obtain ⟨mp,hmp,hnmp⟩ : ∃ mp, mp<cyc.length ∧ nxt cyc.length mp=m := by
    by_cases h0 : m=0
    · exact ⟨cyc.length-1,by omega,by unfold nxt; split <;> omega⟩
    · exact ⟨m-1,by omega,by unfold nxt; split <;> omega⟩
  have hnm := nxt_lt cyc.length m (by omega)
  have st1 := (cycle_face hf hc mp hmp).1
  have hb1 := (cycle_face hf hc mp hmp).2.2.1
  rw [hnmp] at st1
  have st2 := (cycle_face hf hc m hm).1
  have hb2 := (cycle_face hf hc m hm).2.2.2.1
  have hmem1 := hc.2.2.2 mp hmp
  rw [hnmp] at hmem1
  have hmem2 := hc.2.2.2 m hm
  by_cases e1 : dot3 (scale3 t (normal vs g)) (sub3 (pointAt vs (cyc.getD mp 0)) (pointAt vs g.a))=0
  · exact finish _ _ st1 hmem1 e1 hm0
  by_cases e2 : dot3 (scale3 t (normal vs g))
      (sub3 (pointAt vs (cyc.getD (nxt cyc.length m) 0)) (pointAt vs g.a))=0
  · exact finish _ _ st2 hmem2 hm0 e2
  exfalso
  have l1 := hle _ hb1
  have l2 := hle _ hb2
  obtain ⟨q,hqn,hqa,hqm,hqz⟩ : ∃ q, q<vs.length ∧ q≠g.a ∧ q≠cyc.getD m 0 ∧
      dot3 (scale3 t (normal vs g)) (sub3 (pointAt vs q) (pointAt vs g.a))=0 := by
    by_cases hq : g.b=cyc.getD m 0
    · exact ⟨g.c,hcn,by omega,by omega,hzc⟩
    · exact ⟨g.b,by omega,by omega,hq,hzb⟩
  have hq1 : q≠cyc.getD mp 0 := fun h => e1 (by rw [←h]; exact hqz)
  have hq2 : q≠cyc.getD (nxt cyc.length m) 0 := fun h => e2 (by rw [←h]; exact hqz)
  have p1 := hor mp hmp q hqn hqa hq1 (by rw [hnmp]; exact hqm)
  rw [hnmp] at p1
  have p2 := hor m hm q hqn hqa hqm hq2
  exact edge_core (sub3 (pointAt vs (cyc.getD m 0)) (pointAt vs g.a))
    (sub3 (pointAt vs (cyc.getD mp 0)) (pointAt vs g.a))
    (sub3 (pointAt vs (cyc.getD (nxt cyc.length m) 0)) (pointAt vs g.a))
    (sub3 (pointAt vs q) (pointAt vs g.a)) (scale3 t (normal vs g)) s hm0 hqz
    (by grind) (by grind) p1 p2


/-! ## 6. The literal hull scan accepts exactly the certified faces -/

theorem sq3_zero {w : Q3} (h : sq3 w=0) : w.x=0 ∧ w.y=0 ∧ w.z=0 := by
  have h1 := rational_square_nonneg w.x
  have h2 := rational_square_nonneg w.y
  have h3 := rational_square_nonneg w.z
  unfold sq3 dot3 at h
  have e1 : w.x*w.x=0 := by grind
  have e2 : w.y*w.y=0 := by grind
  have e3 : w.z*w.z=0 := by grind
  exact ⟨by grind,by grind,by grind⟩

theorem ori_at_a (vs : List Q3) (a b c : Nat) : ori vs a b c a=0 := orient_at_p _ _ _
theorem ori_at_b (vs : List Q3) (a b c : Nat) : ori vs a b c b=0 := orient_at_q _ _ _
theorem ori_at_c (vs : List Q3) (a b c : Nat) : ori vs a b c c=0 := orient_at_r _ _ _

/-- A strictly supporting listed face: the zero rows are exactly its three corners. -/
theorem ori_zero_iff {vs : List Q3} {a b c : Nat} (hst : StrictTri vs a b c) (x : Nat)
    (hx : x<vs.length) : ori vs a b c x=0 ↔ (x=a ∨ x=b ∨ x=c) := by
  constructor
  · intro h0
    by_cases h1 : x=a
    · exact Or.inl h1
    by_cases h2 : x=b
    · exact Or.inr (Or.inl h2)
    by_cases h3 : x=c
    · exact Or.inr (Or.inr h3)
    rcases hst with h | h
    · have := h x hx h1 h2 h3; grind
    · have := h x hx h1 h2 h3; grind
  · rintro (rfl | rfl | rfl)
    · exact ori_at_a _ _ _ _
    · exact ori_at_b _ _ _ _
    · exact ori_at_c _ _ _ _

theorem exists_off_face (n a b c : Nat) (hn : 4≤n) : ∃ x, x<n ∧ x≠a ∧ x≠b ∧ x≠c := by
  by_cases h0 : 0≠a ∧ 0≠b ∧ 0≠c
  · exact ⟨0,by omega,h0⟩
  by_cases h1 : 1≠a ∧ 1≠b ∧ 1≠c
  · exact ⟨1,by omega,h1⟩
  by_cases h2 : 2≠a ∧ 2≠b ∧ 2≠c
  · exact ⟨2,by omega,h2⟩
  exact ⟨3,by omega,by omega,by omega,by omega⟩

theorem pointAt_eq_getElem (vs : List Q3) (i : Nat) (h : i<vs.length) : pointAt vs i=vs[i] := by
  unfold pointAt; rw [←List.getElem_eq_getD (h:=h)]

theorem mem_pointAt (vs : List Q3) (p : Q3) (hp : p∈vs) : ∃ i, i<vs.length ∧ p=pointAt vs i := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
  exact ⟨i,hi,by rw [pointAt_eq_getElem vs i hi]; exact he.symm⟩

section Cert
variable {vs : List Q3} {fs : List FacetLabel}

theorem cert_nodup (hcert : HullCertificate vs fs) : vs.Nodup := by
  obtain ⟨_,_,hf,hlink⟩ := hcert
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  rw [←pointAt_eq_getElem vs i hi,←pointAt_eq_getElem vs j hj] at heq
  obtain ⟨cyc,hc⟩ := hlink i hi
  have hk : 3≤cyc.length := hc.1
  -- a cycle face at `i` not containing `j`
  obtain ⟨m,hm,hjm,hjm'⟩ : ∃ m, m<cyc.length ∧ j≠cyc.getD m 0 ∧ j≠cyc.getD (nxt cyc.length m) 0 := by
    by_cases hj' : j∈cyc
    · obtain ⟨q,hq,hqe⟩ := List.mem_iff_getElem.mp hj'
      have hqj : cyc.getD q 0=j := by rw [←List.getElem_eq_getD (h:=hq)]; exact hqe
      have h1 := nxt_lt cyc.length q (by omega)
      have h2 := nxt_lt cyc.length (nxt cyc.length q) (by omega)
      refine ⟨nxt cyc.length q,h1,?_,?_⟩
      · rw [←hqj]; exact getD_ne_of_ne _ hc.2.1 _ _ hq h1 (by unfold nxt; split <;> omega)
      · rw [←hqj]; exact getD_ne_of_ne _ hc.2.1 _ _ hq h2 (by unfold nxt; split <;> split <;> omega)
    · exact ⟨0,by omega,fun h => hj' (by rw [h]; exact getD_mem_of_lt _ _ (by omega)),
        fun h => hj' (by rw [h]; exact getD_mem_of_lt _ _ (nxt_lt _ _ (by omega)))⟩
  have hst := (cycle_face hf hc m hm).1
  have hz : ori vs i (cyc.getD m 0) (cyc.getD (nxt cyc.length m) 0) j=0 := by
    unfold ori; rw [←heq]; exact orient_at_p _ _ _
  rcases (ori_zero_iff hst j hj).mp hz with h | h | h
  · exact (Nat.ne_of_lt hij) h.symm
  · exact hjm h
  · exact hjm' h

/-- The points are not coplanar: some vertex is off every plane through vertex `0`. -/
theorem cert_not_coplanar (hcert : HullCertificate vs fs) (m y : Q3) (hy : dot3 m y≠0) :
    ∃ x, x<vs.length ∧ dot3 m (sub3 (pointAt vs x) (pointAt vs 0))≠0 := by
  obtain ⟨h4,_,hf,hlink⟩ := hcert
  obtain ⟨cyc,hc⟩ := hlink 0 (by omega)
  obtain ⟨hst,_,hb,hc',_⟩ := cycle_face hf hc 0 (by have := hc.1; omega)
  by_cases hall : ∀ x, x<vs.length → dot3 m (sub3 (pointAt vs x) (pointAt vs 0))=0
  · exfalso
    obtain ⟨x,hx,h1,h2,h3⟩ := exists_off_face vs.length 0 (cyc.getD 0 0)
      (cyc.getD (nxt cyc.length 0) 0) h4
    have hz : ori vs 0 (cyc.getD 0 0) (cyc.getD (nxt cyc.length 0) 0) x=0 :=
      det3_coplanar _ _ _ m y hy (hall _ hb) (hall _ hc') (hall _ hx)
    rcases (ori_zero_iff hst x hx).mp hz with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  · exact Classical.byContradiction fun hno => hall fun x hx =>
      Classical.byContradiction fun hne => hno ⟨x,hx,hne⟩

theorem cert_fullDimension (hcert : HullCertificate vs fs) : fullDimension vs=true := by
  have hnd := cert_nodup hcert
  have h4 := hcert.1
  have hne : pointAt vs 1≠pointAt vs 0 := fun h =>
    absurd (HullEdgeIncidence.pointAt_index_injective vs hnd 1 0 (by omega) (by omega) h) (by omega)
  have hu : (sub3 (pointAt vs 1) (pointAt vs 0)).x≠0 ∨ (sub3 (pointAt vs 1) (pointAt vs 0)).y≠0 ∨
      (sub3 (pointAt vs 1) (pointAt vs 0)).z≠0 := by
    apply Classical.byContradiction
    intro hno
    apply hne
    have e1 : (sub3 (pointAt vs 1) (pointAt vs 0)).x=0 := Classical.byContradiction fun h => hno (Or.inl h)
    have e2 : (sub3 (pointAt vs 1) (pointAt vs 0)).y=0 :=
      Classical.byContradiction fun h => hno (Or.inr (Or.inl h))
    have e3 : (sub3 (pointAt vs 1) (pointAt vs 0)).z=0 :=
      Classical.byContradiction fun h => hno (Or.inr (Or.inr h))
    unfold sub3 at e1 e2 e3
    cases h1 : pointAt vs 1
    cases h0 : pointAt vs 0
    rw [h1,h0] at e1 e2 e3
    simp only [Q3.mk.injEq] at *
    exact ⟨by grind,by grind,by grind⟩
  unfold fullDimension
  dsimp only
  split
  next hfind =>
    exfalso
    have hcol : ∀ x, x<vs.length →
        cross3 (sub3 (pointAt vs 1) (pointAt vs 0)) (sub3 (pointAt vs x) (pointAt vs 0))=⟨0,0,0⟩ := by
      intro x hx
      by_cases hx0 : x=0
      · subst hx0; unfold cross3 sub3; simp only [Q3.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
      by_cases hx1 : x=1
      · subst hx1; unfold cross3 sub3; simp only [Q3.mk.injEq]; exact ⟨by grind,by grind,by grind⟩
      have hmem : pointAt vs x∈vs.drop 2 := by
        rw [pointAt_eq_getElem vs x hx]
        have hl : x-2<(vs.drop 2).length := by rw [List.length_drop]; omega
        have := List.getElem_mem hl
        rw [List.getElem_drop] at this
        have e : 2+(x-2)=x := by omega
        simp only [e] at this
        exact this
      have h := List.find?_eq_none.mp hfind _ hmem
      simp only [decide_eq_true_eq,Classical.not_not] at h
      obtain ⟨a,b,c⟩ := sq3_zero h
      cases hc : cross3 (sub3 (pointAt vs 1) (pointAt vs 0)) (sub3 (pointAt vs x) (pointAt vs 0))
      rw [hc] at a b c
      simp only [Q3.mk.injEq]
      exact ⟨a,b,c⟩
    have hcomp : ∀ x, x<vs.length →
        (cross3 (sub3 (pointAt vs 1) (pointAt vs 0)) (sub3 (pointAt vs x) (pointAt vs 0))).y=0 ∧
        (cross3 (sub3 (pointAt vs 1) (pointAt vs 0)) (sub3 (pointAt vs x) (pointAt vs 0))).z=0 := by
      intro x hx; rw [hcol x hx]; exact ⟨rfl,rfl⟩
    generalize sub3 (pointAt vs 1) (pointAt vs 0)=u at hu hcomp
    by_cases hxy : u.x≠0 ∨ u.y≠0
    · have hy : dot3 ⟨-u.y,u.x,0⟩ (if u.x≠0 then ⟨0,1,0⟩ else ⟨1,0,0⟩)≠0 := by
        by_cases h : u.x≠0
        · simp only [h,ne_eq,not_false_eq_true,↓reduceIte]; unfold dot3; grind
        · simp only [h,↓reduceIte]; unfold dot3; grind
      obtain ⟨x,hx,hx'⟩ := cert_not_coplanar hcert _ _ hy
      apply hx'
      have := (hcomp x hx).2
      unfold cross3 at this; unfold dot3; simp only at this ⊢; grind
    · have hz : u.z≠0 := by grind
      have hy : dot3 ⟨u.z,0,-u.x⟩ ⟨1,0,0⟩≠0 := by unfold dot3; grind
      obtain ⟨x,hx,hx'⟩ := cert_not_coplanar hcert _ _ hy
      apply hx'
      have := (hcomp x hx).1
      unfold cross3 at this; unfold dot3; simp only at this ⊢; grind
  next v hfind =>
    have hv := List.find?_some hfind
    simp only [decide_eq_true_eq] at hv
    obtain ⟨x,hx,hx'⟩ := cert_not_coplanar hcert _ _ hv
    rw [List.any_eq_true]
    exact ⟨pointAt vs x,pointAt_mem vs x hx,by simpa using hx'⟩


/-- Every listed face passes the literal `supporting` test. -/
theorem cert_supporting (hcert : HullCertificate vs fs) (f : FacetLabel) (hf : f∈fs) :
    supporting vs f=true := by
  obtain ⟨h4,_,hfs,_⟩ := hcert
  obtain ⟨h1,h2,h3,hst⟩ := hfs f hf
  obtain ⟨x,hx,hx1,hx2,hx3⟩ := exists_off_face vs.length f.a f.b f.c h4
  have hN : sq3 (normal vs f)≠0 := by
    intro h
    obtain ⟨e1,e2,e3⟩ := sq3_zero h
    have hz : ori vs f.a f.b f.c x=0 := by
      show dot3 (normal vs f) _=0
      unfold dot3; rw [e1,e2,e3]; grind
    rcases (ori_zero_iff hst x hx).mp hz with h | h | h
    · exact hx1 h
    · exact hx2 h
    · exact hx3 h
  simp only [supporting,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true,
    signs,List.mem_map]
  refine ⟨hN,?_⟩
  rcases hst with h | h
  · left
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨i,hc,rfl⟩ := mem_pointAt vs p hp
    show 0≤ori vs f.a f.b f.c i
    by_cases hi : i=f.a ∨ i=f.b ∨ i=f.c
    · rw [(ori_zero_iff (Or.inl h) i hc).mpr hi]; grind
    · have := h i hc (by omega) (by omega) (by omega); grind
  · right
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨i,hc,rfl⟩ := mem_pointAt vs p hp
    show ori vs f.a f.b f.c i≤0
    by_cases hi : i=f.a ∨ i=f.b ∨ i=f.c
    · rw [(ori_zero_iff (Or.inr h) i hc).mpr hi]; grind
    · have := h i hc (by omega) (by omega) (by omega); grind

theorem cert_filter (hcert : HullCertificate vs fs) :
    (candidates vs.length).filter (supporting vs)=fs := by
  symm
  apply FacetOrder.eq_filtered_candidates fs vs.length (supporting vs) hcert.2.1
  intro f
  constructor
  · intro hf
    obtain ⟨h1,h2,h3,_⟩ := hcert.2.2.1 f hf
    exact ⟨(mem_candidates _ f).mpr ⟨h1,h2,h3⟩,cert_supporting hcert f hf⟩
  · rintro ⟨hc,hs⟩
    exact supporting_mem_of_certificate hcert f hc hs

theorem cert_exactlyThreeZeros (hcert : HullCertificate vs fs) (f : FacetLabel) (hf : f∈fs) :
    exactlyThreeZeros vs f=true := by
  have hnd := cert_nodup hcert
  obtain ⟨h1,h2,h3,hst⟩ := hcert.2.2.1 f hf
  let a := pointAt vs f.a
  let b := pointAt vs f.b
  let c := pointAt vs f.c
  let zs := vs.filter (fun q => decide (dot3 (normal vs f) (sub3 q a)=0))
  have ha : a∈vs := pointAt_mem vs f.a (by omega)
  have hb : b∈vs := pointAt_mem vs f.b (by omega)
  have hc : c∈vs := pointAt_mem vs f.c h3
  have hza : dot3 (normal vs f) (sub3 a a)=0 := by unfold dot3 sub3; grind
  have hzb : dot3 (normal vs f) (sub3 b a)=0 := cross3_dot_left _ _
  have hzc : dot3 (normal vs f) (sub3 c a)=0 := cross3_dot_right _ _
  have hsub : zs⊆[a,b,c] := by
    intro q hq
    obtain ⟨hqm,hqz⟩ := List.mem_filter.mp hq
    obtain ⟨i,hi,rfl⟩ := mem_pointAt vs q hqm
    have hz : ori vs f.a f.b f.c i=0 := of_decide_eq_true hqz
    rcases (ori_zero_iff hst i hi).mp hz with rfl | rfl | rfl <;> simp [a,b,c]
  have hback : [a,b,c]⊆zs := by
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact List.mem_filter.mpr ⟨ha,by simp [hza]⟩
    · exact List.mem_filter.mpr ⟨hb,by simp [hzb]⟩
    · exact List.mem_filter.mpr ⟨hc,by simp [hzc]⟩
  have inj := HullEdgeIncidence.pointAt_index_injective vs hnd
  have hab : a≠b := fun h => absurd (inj _ _ (by omega) (by omega) h) (by omega)
  have hac : a≠c := fun h => absurd (inj _ _ (by omega) (by omega) h) (by omega)
  have hbc : b≠c := fun h => absurd (inj _ _ (by omega) (by omega) h) (by omega)
  have hnc : [a,b,c].Nodup := by simp [hab,hac,hbc]
  have hnzs : zs.Nodup := hnd.filter _
  have hle := hnzs.length_le_of_subset hsub
  have hge := hnc.length_le_of_subset hback
  have hlen : zs.length=3 := by simp only [List.length_cons,List.length_nil] at hle hge; omega
  simpa [exactlyThreeZeros,signs,List.filter_map,Function.comp_def,zs,a] using hlen

theorem cert_covered (hcert : HullCertificate vs fs) :
    (List.range vs.length).all (fun i => fs.any (fun f => containsVertex f i))=true := by
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  obtain ⟨cyc,hc⟩ := hcert.2.2.2 i hi
  rw [List.any_eq_true]
  refine ⟨_,hc.2.2.2 0 (by have := hc.1; omega),?_⟩
  have := (sort3_mem i (cyc.getD 0 0) (cyc.getD (nxt cyc.length 0) 0) i).mpr (Or.inl rfl)
  simp only [containsVertex,decide_eq_true_eq]
  exact this

/-- **Lemma V5 in Lean.** A hull certificate makes the unchanged literal hull scan return
exactly the certified face list. -/
theorem hullFacets_of_certificate (hcert : HullCertificate vs fs) : hullFacets vs=some fs := by
  have h1 : (decide (4≤vs.length ∧ vs.Nodup) && fullDimension vs)=true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨hcert.1,cert_nodup hcert⟩,cert_fullDimension hcert⟩
  have h3 : fs.all (exactlyThreeZeros vs)=true := by
    rw [List.all_eq_true]; exact cert_exactlyThreeZeros hcert
  unfold hullFacets
  rw [cert_filter hcert]
  simp only [h1,h3,cert_covered hcert,Bool.and_self,↓reduceIte]

end Cert

/-- The unchanged mesh constructor accepts every record whose points and face labels carry a
hull certificate and whose doubled areas are exact and positive. -/
theorem meshFromData_of_certificate (d : Data) (hcert : HullCertificate (points d) (faceLabels d))
    (harea : MeshValidationComplete.InputAreas d) : ∃ m, meshFromData d=some m :=
  MeshValidationComplete.meshFromData_exists_of_hull_and_areas d (hullFacets_of_certificate hcert)
    harea

end ConvexUnfolding.SectionI.Val
