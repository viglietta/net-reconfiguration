module

public import ConvexUnfolding.Nets.Strong.GluedPart

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Lemma 1.12 (gluing inside a subtree = gluing in the whole tree), mesh level

Module `ConvexUnfolding.Nets.Strong.SubtreeGlue`,
namespace `ConvexUnfolding.SectionI.Strong.SubtreeGlue`.

The design notes Lemma 1.12: if `X` is a set of faces connected in the dual tree `R`, then two
corners of faces of `X` are identified through the hinges of `R` iff they are identified through
the hinges of `R` inside `X`. The prose proof walks around the vertex. The Lean proof below uses
a *gate*: every face outside `X` is sent to the face of `X` at which its branch of the tree is
attached. An identification chain that leaves `X` at a face `x` must come back through `x`, at a
corner with the same spatial point, which is the same corner of `x` because the corners of a face
are distinct points (`CornersDistinct`). No cyclic order around vertices and no angle is used.

Proved (no polytope assumption beyond `CornersDistinct`):

* `identified_mono`: a sub-mask identifies less (the easy direction of Lemma 1.12);
* **`subtree_identified_of_gate`** (abstract form): given `inX : Nat → Bool`, a second mask
  `maskX` containing every retained edge of `mask` with both faces in `X`, and any `gate` with
  `gate h < F`, `gate face1 = face0` across a retained edge leaving `X` (both orientations) and
  `gate face0 = gate face1` along a retained edge outside `X`, then
  `MeshIdentified m mask (f,c) (g,d)` with `f, g ∈ X` implies `MeshIdentified m maskX (f,c) (g,d)`;
* the gate of a route: `gateV`/`gateOf`, built from the parent pointers of a valid route
  (`RouteValid`), for any `X` that is *parent-closed below its least visit* (`ParentClosed`), and
  its three gate properties (`gateOf_lt`, `gateOf_enter`, `gateOf_out`);
* **`parentClosed_of_connected`**: a face set connected through retained edges inside it
  (`SubtreeConnected`) is parent-closed in every valid route;
* **`lemma112`**: on a valid mesh with a valid route and `CornersDistinct`, for `X` connected
  through retained edges inside `X` and `maskX ⊇ mask|X`, identification under `mask` between
  corners of faces of `X` implies identification under `maskX`;
* `lemma112_iff`: the equivalence when also `maskX ⊆ mask`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.SubtreeGlue

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI.Strong.MeshGlue
open ConvexUnfolding.SectionI.Strong.LemmaP

/-! ### The easy direction -/

theorem identified_mono (m : Mesh) (mask maskX : List Bool)
    (hle : ∀ ei, ei<m.edges.length → maskX.getD ei false=true → mask.getD ei false=true)
    {c d : Nat × Nat} (h : MeshIdentified m maskX c d) : MeshIdentified m mask c d := by
  induction h with
  | refl c => exact MeshIdentified.refl c
  | left ei he hb => exact MeshIdentified.left ei he (hle ei he hb)
  | right ei he hb => exact MeshIdentified.right ei he (hle ei he hb)
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### The abstract gate argument -/

section Abstract

variable (m : Mesh) (maskX : List Bool) (inX : Nat → Bool) (gate : Nat → Nat)

/-- `c'` represents `c` inside `X`: `c` itself if its face is in `X`, otherwise the corner of
the gate face at the same spatial point. -/
def RelX (c c' : Nat × Nat) : Prop :=
  (inX c.1=true ∧ c'=c) ∨ (inX c.1=false ∧ c'.1=gate c.1 ∧ c'.2<3 ∧ pointOf m c'=pointOf m c)

/-- An outside corner whose point is not a corner point of its gate face. -/
def FreeX (c : Nat × Nat) : Prop :=
  inX c.1=false ∧ ∀ k, k<3 → pointOf m (gate c.1, k)≠pointOf m c

/-- The invariant carried along an identification chain. -/
def TX (u w : Nat × Nat) : Prop :=
  (∃ u' w', RelX m inX gate u u' ∧ RelX m inX gate w w' ∧ MeshIdentified m maskX u' w') ∨
  (FreeX m inX gate u ∧ FreeX m inX gate w ∧ gate u.1=gate w.1 ∧ pointOf m u=pointOf m w)

theorem relX_or_free (c : Nat × Nat) : (∃ c', RelX m inX gate c c') ∨ FreeX m inX gate c := by
  cases h : inX c.1
  · by_cases hk : ∃ k, k<3 ∧ pointOf m (gate c.1, k)=pointOf m c
    · obtain ⟨k, hk3, hp⟩ := hk
      exact Or.inl ⟨(gate c.1, k), Or.inr ⟨h, rfl, hk3, hp⟩⟩
    · exact Or.inr ⟨h, fun k h3 hp => hk ⟨k, h3, hp⟩⟩
  · exact Or.inl ⟨c, Or.inl ⟨h, rfl⟩⟩

theorem relX_unique (hcd : CornersDistinct m) (hgF : ∀ h, gate h<m.faces.length)
    {c c' c'' : Nat × Nat} (h1 : RelX m inX gate c c') (h2 : RelX m inX gate c c'') : c'=c'' := by
  rcases h1 with ⟨ht1, e1⟩ | ⟨hx1, g1, l1, p1⟩ <;> rcases h2 with ⟨ht2, e2⟩ | ⟨hx2, g2, l2, p2⟩
  · rw [e1, e2]
  · rw [ht1] at hx2; exact Bool.noConfusion hx2
  · rw [ht2] at hx1; exact Bool.noConfusion hx1
  · have hp : pointOf m c'=pointOf m c'' := p1.trans p2.symm
    have hf : fin3 c'.2=fin3 c''.2 := by
      refine Classical.byContradiction fun hne => ?_
      apply hcd (gate c.1) (hgF _) _ _ hne
      simp only [pointOf] at hp
      rw [g1, g2] at hp
      exact hp
    have h2' : c'.2=c''.2 := by
      have := congrArg Fin.val hf
      rwa [fin3_lt _ l1, fin3_lt _ l2] at this
    exact Prod.ext (g1.trans g2.symm) h2'

theorem relX_free {c c' : Nat × Nat} (h : RelX m inX gate c c') (hf : FreeX m inX gate c) : False := by
  rcases h with ⟨ht, _⟩ | ⟨_, g1, l1, p1⟩
  · have h1 := hf.1; rw [ht] at h1; exact Bool.noConfusion h1
  · have e : (gate c.1, c'.2)=c' := Prod.ext g1.symm rfl
    exact hf.2 c'.2 l1 (by rw [e]; exact p1)

theorem tX_refl (c : Nat × Nat) : TX m maskX inX gate c c := by
  rcases relX_or_free m inX gate c with ⟨c', h⟩ | h
  · exact Or.inl ⟨c', c', h, h, MeshIdentified.refl c'⟩
  · exact Or.inr ⟨h, h, rfl, rfl⟩

theorem tX_symm {u w : Nat × Nat} (h : TX m maskX inX gate u w) : TX m maskX inX gate w u := by
  rcases h with ⟨u', w', h1, h2, hi⟩ | ⟨f1, f2, g, p⟩
  · exact Or.inl ⟨w', u', h2, h1, hi.symm⟩
  · exact Or.inr ⟨f2, f1, g.symm, p.symm⟩

theorem tX_trans (hcd : CornersDistinct m) (hgF : ∀ h, gate h<m.faces.length) {u w z : Nat × Nat}
    (h1 : TX m maskX inX gate u w) (h2 : TX m maskX inX gate w z) : TX m maskX inX gate u z := by
  rcases h1 with ⟨u', w', a1, a2, i1⟩ | ⟨f1, f2, g1, p1⟩ <;>
    rcases h2 with ⟨w'', z', b1, b2, i2⟩ | ⟨f3, f4, g2, p2⟩
  · have e := relX_unique m inX gate hcd hgF a2 b1
    rw [← e] at i2
    exact Or.inl ⟨u', z', a1, b2, i1.trans i2⟩
  · exact (relX_free m inX gate a2 f3).elim
  · exact (relX_free m inX gate b1 f2).elim
  · exact Or.inr ⟨f1, f4, g1.trans g2, p1.trans p2⟩

/-- One generator step of the identification chain. -/
theorem tX_edge (f0 f1 a b : Nat) (ha : a<3) (hb : b<3)
    (hX : inX f0=true → inX f1=true → MeshIdentified m maskX (f0, a) (f1, b))
    (h01 : inX f0=true → inX f1=false → gate f1=f0)
    (h10 : inX f0=false → inX f1=true → gate f0=f1)
    (hout : inX f0=false → inX f1=false → gate f0=gate f1)
    (hp : pointOf m (f0, a)=pointOf m (f1, b)) : TX m maskX inX gate (f0, a) (f1, b) := by
  cases h0 : inX f0 <;> cases h1 : inX f1
  · have hg := hout h0 h1
    rcases relX_or_free m inX gate (f0, a) with ⟨u', hu⟩ | hu
    · rcases hu with ⟨ht, _⟩ | ⟨_, g1, l1, p1⟩
      · simp only at ht; rw [h0] at ht; exact Bool.noConfusion ht
      · refine Or.inl ⟨u', u', Or.inr ⟨h0, g1, l1, p1⟩, Or.inr ⟨h1, ?_, l1, p1.trans hp⟩, MeshIdentified.refl _⟩
        exact g1.trans hg
    · refine Or.inr ⟨hu, ⟨h1, fun k hk e => hu.2 k hk ?_⟩, hg, hp⟩
      simp only at e ⊢
      rw [hg, e, hp]
  · exact Or.inl ⟨(f1, b), (f1, b), Or.inr ⟨h0, (h10 h0 h1).symm, hb, hp.symm⟩, Or.inl ⟨h1, rfl⟩,
      MeshIdentified.refl _⟩
  · exact Or.inl ⟨(f0, a), (f0, a), Or.inl ⟨h0, rfl⟩, Or.inr ⟨h1, (h01 h0 h1).symm, ha, hp⟩,
      MeshIdentified.refl _⟩
  · exact Or.inl ⟨(f0, a), (f1, b), Or.inl ⟨h0, rfl⟩, Or.inl ⟨h1, rfl⟩, hX h0 h1⟩

/-- `maskX` keeps every retained edge of `mask` with both faces in `X`. -/
def SubMask (m : Mesh) (mask maskX : List Bool) (inX : Nat → Bool) : Prop :=
  ∀ ei, ei<m.edges.length → mask.getD ei false=true → inX (edgeAt m ei).face0=true →
    inX (edgeAt m ei).face1=true → maskX.getD ei false=true

/-- The three gate properties along the retained edges of `mask`. -/
def GateProps (m : Mesh) (mask : List Bool) (inX : Nat → Bool) (gate : Nat → Nat) : Prop :=
  (∀ h, gate h<m.faces.length) ∧
  (∀ ei, ei<m.edges.length → mask.getD ei false=true → inX (edgeAt m ei).face0=true →
    inX (edgeAt m ei).face1=false → gate (edgeAt m ei).face1=(edgeAt m ei).face0) ∧
  (∀ ei, ei<m.edges.length → mask.getD ei false=true → inX (edgeAt m ei).face0=false →
    inX (edgeAt m ei).face1=true → gate (edgeAt m ei).face0=(edgeAt m ei).face1) ∧
  (∀ ei, ei<m.edges.length → mask.getD ei false=true → inX (edgeAt m ei).face0=false →
    inX (edgeAt m ei).face1=false → gate (edgeAt m ei).face0=gate (edgeAt m ei).face1)

theorem tX_of_identified (mask : List Bool) (hm : MeshValid m) (hcd : CornersDistinct m)
    (hG : GateProps m mask inX gate) (hsub : SubMask m mask maskX inX)
    {u w : Nat × Nat} (h : MeshIdentified m mask u w) : TX m maskX inX gate u w := by
  obtain ⟨hgF, h01, h10, hout⟩ := hG
  induction h with
  | refl c => exact tX_refl m maskX inX gate c
  | left ei he hb =>
    exact tX_edge m maskX inX gate _ _ _ _ (edgeAt m ei).left0.isLt (edgeAt m ei).left1.isLt
      (fun a b => MeshIdentified.left ei he (hsub ei he hb a b)) (h01 ei he hb) (h10 ei he hb) (hout ei he hb)
      (meshIdentified_point m mask hm _ _ (MeshIdentified.left ei he hb))
  | right ei he hb =>
    exact tX_edge m maskX inX gate _ _ _ _ (edgeAt m ei).right0.isLt (edgeAt m ei).right1.isLt
      (fun a b => MeshIdentified.right ei he (hsub ei he hb a b)) (h01 ei he hb) (h10 ei he hb) (hout ei he hb)
      (meshIdentified_point m mask hm _ _ (MeshIdentified.right ei he hb))
  | symm _ ih => exact tX_symm m maskX inX gate ih
  | trans _ _ ih1 ih2 => exact tX_trans m maskX inX gate hcd hgF ih1 ih2

/-- **Lemma 1.12, abstract gate form.** -/
theorem subtree_identified_of_gate (mask : List Bool) (hm : MeshValid m) (hcd : CornersDistinct m)
    (hG : GateProps m mask inX gate) (hsub : SubMask m mask maskX inX)
    {f g c d : Nat} (hf : inX f=true) (hg : inX g=true)
    (h : MeshIdentified m mask (f, c) (g, d)) : MeshIdentified m maskX (f, c) (g, d) := by
  rcases tX_of_identified m maskX inX gate mask hm hcd hG hsub h with ⟨u', w', r1, r2, hi⟩ | ⟨fr, _⟩
  · have e1 := relX_unique m inX gate hcd hG.1 (c := (f, c)) (Or.inl ⟨hf, rfl⟩) r1
    have e2 := relX_unique m inX gate hcd hG.1 (c := (g, d)) (Or.inl ⟨hg, rfl⟩) r2
    rw [← e1, ← e2] at hi
    exact hi
  · have h1 := fr.1
    simp only at h1
    rw [hf] at h1
    exact Bool.noConfusion h1

end Abstract

/-! ### The gate of a valid route -/

section Gate

variable (r : List Visit) (inX : Nat → Bool) (a : Nat)

/-- Membership of a visit's face. -/
def inV (i : Nat) : Bool := inX (visitAt r i).source

/-- Climb the parents until `X` is met (or the root, which is sent to `a`). -/
def gateF : Nat → Nat → Nat
  | 0, _ => a
  | n+1, i => if inV r inX i=true then i else if i=0 then a else gateF n (visitAt r i).parent

def gateV (i : Nat) : Nat := gateF r inX a (i+1) i

theorem gateF_succ (n i : Nat) : gateF r inX a (n+1) i =
    (if inV r inX i=true then i else if i=0 then a else gateF r inX a n (visitAt r i).parent) := rfl

/-- `X` is parent-closed below its least visit `a`. -/
def ParentClosed : Prop :=
  a<r.length ∧ inV r inX a=true ∧ (∀ i, i<r.length → inV r inX i=true → a≤i) ∧
  (∀ i, 0<i → i<r.length → inV r inX i=true → i≠a → inV r inX (visitAt r i).parent=true)

theorem gateF_stable (hpar : ∀ i, 0<i → i<r.length → (visitAt r i).parent<i) :
    ∀ n k i, i<r.length → i<n → i<k → gateF r inX a n i=gateF r inX a k i := by
  intro n
  induction n with
  | zero => intro k i _ h; omega
  | succ n ih =>
    intro k i hi hn hk
    obtain ⟨k', rfl⟩ : ∃ k', k=k'+1 := ⟨k-1, by omega⟩
    rw [gateF_succ, gateF_succ]
    split
    · rfl
    · split
      · rfl
      · have hp := hpar i (by omega) hi
        exact ih k' _ (by omega) (by omega) (by omega)

theorem gateV_in (i : Nat) (h : inV r inX i=true) : gateV r inX a i=i := by
  unfold gateV; rw [gateF_succ, ite_eq_left h]

theorem gateV_zero (h : inV r inX 0=false) : gateV r inX a 0=a := by
  unfold gateV; rw [gateF_succ]; simp [h]

theorem gateV_step (hpar : ∀ i, 0<i → i<r.length → (visitAt r i).parent<i)
    (i : Nat) (h0 : 0<i) (hi : i<r.length) (h : inV r inX i=false) :
    gateV r inX a i=gateV r inX a (visitAt r i).parent := by
  have hp := hpar i h0 hi
  unfold gateV
  rw [gateF_succ, ite_eq_right (by simp [h]), ite_eq_right (by omega)]
  exact gateF_stable r inX a hpar _ _ _ (by omega) (by omega) (by omega)

theorem gateV_low (hpar : ∀ i, 0<i → i<r.length → (visitAt r i).parent<i) (hpc : ParentClosed r inX a) :
    ∀ b j, j<b → j<a → gateV r inX a j=a := by
  intro b
  induction b with
  | zero => intro j h; omega
  | succ b ih =>
    intro j hj hja
    have hjl : j<r.length := by have := hpc.1; omega
    have hn : inV r inX j=false := by
      cases h : inV r inX j
      · rfl
      · have := hpc.2.2.1 j hjl h; omega
    by_cases h0 : j=0
    · subst h0; exact gateV_zero r inX a hn
    · rw [gateV_step r inX a hpar j (by omega) hjl hn]
      have := hpar j (by omega) hjl
      exact ih _ (by omega) (by omega)

theorem gateV_props (hpar : ∀ i, 0<i → i<r.length → (visitAt r i).parent<i) (hpc : ParentClosed r inX a) :
    ∀ b j, j<b → j<r.length → gateV r inX a j<r.length := by
  intro b
  induction b with
  | zero => intro j h; omega
  | succ b ih =>
    intro j hj hjl
    cases h : inV r inX j
    · by_cases h0 : j=0
      · subst h0; rw [gateV_zero r inX a h]; exact hpc.1
      · rw [gateV_step r inX a hpar j (by omega) hjl h]
        have := hpar j (by omega) hjl
        exact ih _ (by omega) (by omega)
    · rw [gateV_in r inX a j h]; exact hjl

/-- Visit-level gate facts across the link `i — parent i`. -/
theorem gateV_link (hpar : ∀ i, 0<i → i<r.length → (visitAt r i).parent<i) (hpc : ParentClosed r inX a)
    (i : Nat) (h0 : 0<i) (hi : i<r.length) :
    (inV r inX (visitAt r i).parent=true → inV r inX i=false → gateV r inX a i=(visitAt r i).parent) ∧
    (inV r inX i=true → inV r inX (visitAt r i).parent=false → gateV r inX a (visitAt r i).parent=i) ∧
    (inV r inX i=false → inV r inX (visitAt r i).parent=false →
      gateV r inX a i=gateV r inX a (visitAt r i).parent) := by
  have hp := hpar i h0 hi
  refine ⟨fun hpi hni => ?_, fun hii hnp => ?_, fun hni _ => gateV_step r inX a hpar i h0 hi hni⟩
  · rw [gateV_step r inX a hpar i h0 hi hni, gateV_in r inX a _ hpi]
  · have hia : i=a := by
      refine Classical.byContradiction fun hne => ?_
      rw [hpc.2.2.2 i h0 hi hii hne] at hnp
      exact Bool.noConfusion hnp
    rw [gateV_low r inX a hpar hpc _ _ (Nat.lt_succ_self _) (by omega), hia]

end Gate

/-- The gate in mesh numbering. -/
def gateOf (m : Mesh) (r : List Visit) (inX : Nat → Bool) (a h : Nat) : Nat :=
  if h<m.faces.length then (visitAt r (gateV r inX a (sourceToOrder r h))).source else 0

theorem route_parent (m : Mesh) (mask : List Bool) (r : List Visit) (hr : RouteValid m mask r) :
    ∀ i, 0<i → i<r.length → (visitAt r i).parent<i :=
  fun i h0 hi => (hr.2.2.2.2.2.2.2.2.1 i h0 hi).1

/-- Every retained edge joins a visit and its parent. -/
theorem edge_visit (m : Mesh) (mask : List Bool) (r : List Visit) (hr : RouteValid m mask r)
    (ei : Nat) (he : ei<m.edges.length) (hb : mask.getD ei false=true) :
    ∃ i, 0<i ∧ i<r.length ∧
      (((edgeAt m ei).face0=(visitAt r (visitAt r i).parent).source ∧ (edgeAt m ei).face1=(visitAt r i).source) ∨
       ((edgeAt m ei).face1=(visitAt r (visitAt r i).parent).source ∧ (edgeAt m ei).face0=(visitAt r i).source)) := by
  obtain ⟨i, h0, hi, hei⟩ := hr.2.2.2.2.2.2.2.2.2 ei he hb
  have hl := (hr.2.2.2.2.2.2.2.2.1 i h0 hi).2.2.2
  rw [hei] at hl
  refine ⟨i, h0, hi, ?_⟩
  rcases hl with ⟨a1, a2, _⟩ | ⟨a1, a2, _⟩
  · exact Or.inl ⟨a1, a2⟩
  · exact Or.inr ⟨a1, a2⟩

theorem gateOf_src (m : Mesh) (mask : List Bool) (r : List Visit) (hr : RouteValid m mask r)
    (inX : Nat → Bool) (a i : Nat) (hi : i<r.length) :
    gateOf m r inX a (visitAt r i).source=(visitAt r (gateV r inX a i)).source := by
  obtain ⟨hs, hsto⟩ := hr.2.2.2.2.2.2.1 i hi
  unfold gateOf
  rw [ite_eq_left hs, hsto]

/-- **The gate of a valid route has the three gate properties.** -/
theorem gateProps_of_route (m : Mesh) (mask : List Bool) (r : List Visit) (hr : RouteValid m mask r)
    (inX : Nat → Bool) (a : Nat) (hpc : ParentClosed r inX a) : GateProps m mask inX (gateOf m r inX a) := by
  have hpar := route_parent m mask r hr
  have hlen : r.length=m.faces.length := hr.2.1
  have srcF : ∀ j, j<r.length → (visitAt r j).source<m.faces.length := fun j hj => (hr.2.2.2.2.2.2.1 j hj).1
  have glt : ∀ j, j<r.length → gateV r inX a j<r.length :=
    fun j hj => gateV_props r inX a hpar hpc _ j (Nat.lt_succ_self _) hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    unfold gateOf
    split
    · rename_i hh
      exact srcF _ (glt _ (hr.2.2.2.2.2.2.2.1 h hh).1)
    · have := hr.2.2.1; omega
  all_goals
    intro ei he hb
    obtain ⟨i, h0, hi, hc⟩ := edge_visit m mask r hr ei he hb
    have hp := hpar i h0 hi
    obtain ⟨L1, L2, L3⟩ := gateV_link r inX a hpar hpc i h0 hi
    simp only [inV] at L1 L2 L3
  · intro x0 x1
    rcases hc with ⟨e0, e1⟩ | ⟨e1, e0⟩
    · rw [e0] at x0; rw [e1] at x1
      rw [e1, e0, gateOf_src m mask r hr inX a i hi, L1 x0 x1]
    · rw [e0] at x0; rw [e1] at x1
      rw [e1, e0, gateOf_src m mask r hr inX a _ (by omega), L2 x0 x1]
  · intro x0 x1
    rcases hc with ⟨e0, e1⟩ | ⟨e1, e0⟩
    · rw [e0] at x0; rw [e1] at x1
      rw [e1, e0, gateOf_src m mask r hr inX a _ (by omega), L2 x1 x0]
    · rw [e0] at x0; rw [e1] at x1
      rw [e1, e0, gateOf_src m mask r hr inX a i hi, L1 x1 x0]
  · intro x0 x1
    rcases hc with ⟨e0, e1⟩ | ⟨e1, e0⟩
    · rw [e0] at x0; rw [e1] at x1
      rw [e1, e0, gateOf_src m mask r hr inX a i hi, gateOf_src m mask r hr inX a _ (by omega), L3 x1 x0]
    · rw [e0] at x0; rw [e1] at x1
      rw [e1, e0, gateOf_src m mask r hr inX a i hi, gateOf_src m mask r hr inX a _ (by omega), L3 x0 x1]

/-! ### Connectivity gives parent-closedness -/

/-- Faces reachable from `x0` through retained edges of `mask` with both faces in `X`. -/
inductive ReachIn (m : Mesh) (mask : List Bool) (inX : Nat → Bool) (x0 : Nat) : Nat → Prop where
  | refl : ReachIn m mask inX x0 x0
  | step {y z : Nat} (ei : Nat) : ReachIn m mask inX x0 y → ei<m.edges.length → mask.getD ei false=true →
      (((edgeAt m ei).face0=y ∧ (edgeAt m ei).face1=z) ∨ ((edgeAt m ei).face0=z ∧ (edgeAt m ei).face1=y)) →
      inX y=true → inX z=true → ReachIn m mask inX x0 z

/-- `X` is nonempty and connected through retained edges inside `X` (a subtree). -/
def SubtreeConnected (m : Mesh) (mask : List Bool) (inX : Nat → Bool) : Prop :=
  ∃ x0, x0<m.faces.length ∧ inX x0=true ∧ ∀ y, y<m.faces.length → inX y=true → ReachIn m mask inX x0 y

theorem exists_min (P : Nat → Prop) : ∀ b n, n<b → P n → ∃ a, P a ∧ ∀ i, P i → a≤i := by
  intro b
  induction b with
  | zero => intro n h; omega
  | succ b ih =>
    intro n hn hp
    by_cases h : ∃ i, i<n ∧ P i
    · obtain ⟨i, hi, hpi⟩ := h
      exact ih i (by omega) hpi
    · exact ⟨n, hp, fun i hi => Nat.le_of_not_lt (fun hlt => h ⟨i, hlt, hi⟩)⟩

section Top

variable (r : List Visit) (inX : Nat → Bool)

/-- Climb the parents while they stay in `X`. -/
def topF : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if 0<i ∧ inV r inX (visitAt r i).parent=true then topF n (visitAt r i).parent else i

def topV (i : Nat) : Nat := topF r inX (i+1) i

theorem topF_succ (n i : Nat) : topF r inX (n+1) i =
    (if 0<i ∧ inV r inX (visitAt r i).parent=true then topF r inX n (visitAt r i).parent else i) := rfl

theorem topF_stable (hpar : ∀ i, 0<i → i<r.length → (visitAt r i).parent<i) :
    ∀ n k i, i<r.length → i<n → i<k → topF r inX n i=topF r inX k i := by
  intro n
  induction n with
  | zero => intro k i _ h; omega
  | succ n ih =>
    intro k i hi hn hk
    obtain ⟨k', rfl⟩ : ∃ k', k=k'+1 := ⟨k-1, by omega⟩
    rw [topF_succ, topF_succ]
    split
    · rename_i hc
      have hp := hpar i hc.1 hi
      exact ih k' _ (by omega) (by omega) (by omega)
    · rfl

theorem topV_step (hpar : ∀ i, 0<i → i<r.length → (visitAt r i).parent<i)
    (i : Nat) (h0 : 0<i) (hi : i<r.length) (h : inV r inX (visitAt r i).parent=true) :
    topV r inX i=topV r inX (visitAt r i).parent := by
  have hp := hpar i h0 hi
  unfold topV
  rw [topF_succ, ite_eq_left ⟨h0, h⟩]
  exact topF_stable r inX hpar _ _ _ (by omega) (by omega) (by omega)

theorem topV_stop (i : Nat) (h : ¬(0<i ∧ inV r inX (visitAt r i).parent=true)) : topV r inX i=i := by
  unfold topV
  rw [topF_succ, ite_eq_right h]

end Top

theorem reach_top (m : Mesh) (mask : List Bool) (r : List Visit) (hr : RouteValid m mask r)
    (inX : Nat → Bool) (x0 y : Nat) (h : ReachIn m mask inX x0 y) :
    topV r inX (sourceToOrder r x0)=topV r inX (sourceToOrder r y) := by
  have hpar := route_parent m mask r hr
  induction h with
  | refl => rfl
  | step ei _ he hb hc hy hz ih =>
    rw [ih]
    obtain ⟨i, h0, hi, hc'⟩ := edge_visit m mask r hr ei he hb
    have hp := hpar i h0 hi
    have sto : ∀ j, j<r.length → sourceToOrder r (visitAt r j).source=j := fun j hj => (hr.2.2.2.2.2.2.1 j hj).2
    -- the edge's two faces are the visit `i` and its parent, both in `X`
    have key : ∀ u v, ((u=(visitAt r (visitAt r i).parent).source ∧ v=(visitAt r i).source) ∨
        (v=(visitAt r (visitAt r i).parent).source ∧ u=(visitAt r i).source)) → inX u=true → inX v=true →
        topV r inX (sourceToOrder r u)=topV r inX (sourceToOrder r v) := by
      intro u v huv hu hv
      rcases huv with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2, sto i hi, sto (visitAt r i).parent (by omega)]
        rw [e1] at hu
        exact (topV_step r inX hpar i h0 hi hu).symm
      · rw [e1, e2, sto i hi, sto (visitAt r i).parent (by omega)]
        rw [e1] at hv
        exact topV_step r inX hpar i h0 hi hv
    rcases hc with ⟨f0, f1⟩ | ⟨f0, f1⟩
    · rw [f0, f1] at hc'
      exact key _ _ hc' hy hz
    · rw [f0, f1] at hc'
      rcases hc' with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact key _ _ (Or.inr ⟨a1, a2⟩) hy hz
      · exact key _ _ (Or.inl ⟨a1, a2⟩) hy hz

/-- **A connected face set is parent-closed below its least visit.** -/
theorem parentClosed_of_connected (m : Mesh) (mask : List Bool) (r : List Visit) (hr : RouteValid m mask r)
    (inX : Nat → Bool) (hc : SubtreeConnected m mask inX) : ∃ a, ParentClosed r inX a := by
  have hpar := route_parent m mask r hr
  obtain ⟨x0, hx0, hx0X, hreach⟩ := hc
  obtain ⟨hs0, hs0'⟩ := hr.2.2.2.2.2.2.2.1 x0 hx0
  have hP0 : sourceToOrder r x0<r.length ∧ inV r inX (sourceToOrder r x0)=true := by
    refine ⟨hs0, ?_⟩
    simp only [inV]; rw [hs0']; exact hx0X
  obtain ⟨a, ⟨ha, haX⟩, hmin⟩ := exists_min (fun i => i<r.length ∧ inV r inX i=true) _ _ (Nat.lt_succ_self _) hP0
  have htop : ∀ i, i<r.length → inV r inX i=true → topV r inX i=topV r inX (sourceToOrder r x0) := by
    intro i hi hiX
    obtain ⟨hsi, hsto⟩ := hr.2.2.2.2.2.2.1 i hi
    have := reach_top m mask r hr inX x0 _ (hreach _ hsi hiX)
    rw [hsto] at this
    exact this.symm
  have hta : topV r inX a=a := by
    apply topV_stop
    rintro ⟨h0, hpa⟩
    have hp := hpar a h0 ha
    have := hmin _ ⟨by omega, hpa⟩
    omega
  refine ⟨a, ha, haX, fun i hi hiX => hmin i ⟨hi, hiX⟩, ?_⟩
  intro i h0 hi hiX hne
  refine Classical.byContradiction fun hn => ?_
  have hs := topV_stop r inX i (fun h => hn h.2)
  rw [htop i hi hiX, ← htop a ha haX, hta] at hs
  exact hne hs.symm

/-- **Lemma 1.12 (mesh level).** On a valid mesh with a valid route whose faces have distinct
corner points, let `X` be connected through retained edges inside `X`, and let `maskX` keep every
retained edge of `mask` inside `X`. Then identification under `mask` between corners of two faces
of `X` is identification under `maskX`. -/
theorem lemma112 (m : Mesh) (mask maskX : List Bool) (r : List Visit) (hm : MeshValid m)
    (hr : RouteValid m mask r) (hcd : CornersDistinct m) (inX : Nat → Bool)
    (hc : SubtreeConnected m mask inX) (hsub : SubMask m mask maskX inX)
    {f g c d : Nat} (hf : inX f=true) (hg : inX g=true)
    (h : MeshIdentified m mask (f, c) (g, d)) : MeshIdentified m maskX (f, c) (g, d) := by
  obtain ⟨a, hpc⟩ := parentClosed_of_connected m mask r hr inX hc
  exact subtree_identified_of_gate m maskX inX (gateOf m r inX a) mask hm hcd
    (gateProps_of_route m mask r hr inX a hpc) hsub hf hg h

/-- **Lemma 1.12, both directions**, when `maskX` is exactly a sub-mask of `mask` containing
`mask|X`. -/
theorem lemma112_iff (m : Mesh) (mask maskX : List Bool) (r : List Visit) (hm : MeshValid m)
    (hr : RouteValid m mask r) (hcd : CornersDistinct m) (inX : Nat → Bool)
    (hc : SubtreeConnected m mask inX) (hsub : SubMask m mask maskX inX)
    (hle : ∀ ei, ei<m.edges.length → maskX.getD ei false=true → mask.getD ei false=true)
    {f g c d : Nat} (hf : inX f=true) (hg : inX g=true) :
    MeshIdentified m mask (f, c) (g, d) ↔ MeshIdentified m maskX (f, c) (g, d) :=
  ⟨lemma112 m mask maskX r hm hr hcd inX hc hsub hf hg, identified_mono m mask maskX hle⟩

/-- The glue masks agree (`meshGlueB` reads the corner union-find). -/
theorem lemma112_glue (m : Mesh) (mask maskX : List Bool) (r : List Visit) (hm : MeshValid m)
    (hr : RouteValid m mask r) (hcd : CornersDistinct m) (inX : Nat → Bool)
    (hc : SubtreeConnected m mask inX) (hsub : SubMask m mask maskX inX)
    (hle : ∀ ei, ei<m.edges.length → maskX.getD ei false=true → mask.getD ei false=true)
    (f g c : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hc3 : c<3)
    (hfX : inX f=true) (hgX : inX g=true) :
    meshGlueB m mask f g c=meshGlueB m maskX f g c := by
  apply Bool.eq_iff_iff.mpr
  rw [GluedPart.meshGlueB_iff m mask hm f g c hf hg hc3, GluedPart.meshGlueB_iff m maskX hm f g c hf hg hc3]
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, lemma112 m mask maskX r hm hr hcd inX hc hsub hfX hgX h⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d, hd, identified_mono m mask maskX hle h⟩

end ConvexUnfolding.SectionI.Strong.SubtreeGlue
