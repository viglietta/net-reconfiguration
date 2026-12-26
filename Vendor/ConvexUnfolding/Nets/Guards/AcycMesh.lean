module

public import ConvexUnfolding.Development.MaskAdapter
public import ConvexUnfolding.Development.MaskAdapterCorrectness

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The retained hinges of a valid route form a forest (mesh level, edge-index deletion)

For a mesh `m`, a mask and a route `r` with `MaskAdapter.RouteValid m mask r` (which
`MaskAdapter.check m mask = true` gives for `r = traversal m mask`, by the inherited
`checkRoute_correct`), consider the dual graph on face indices whose edges are the retained labelled
edges (`mask.getD e false = true`). `AdjX m mask p f g` says that a retained edge **other than the edge
index `p`** joins the faces `f` and `g`; `RT` is the reflexive–transitive closure.

Proved (axioms `propext`, `Classical.choice`, `Quot.sound` only):
* **`route_forest`**: deleting any retained edge `p` separates its two faces:
  `¬ RT (AdjX m mask p) (edgeAt m p).face0 (edgeAt m p).face1`.
  Proof: `p` is the edge of a visit `i₀` (edge coverage); the visits whose parent chain passes through
  `i₀` form a set `Sub` that every other retained edge (the edge of a visit `j ≠ i₀`, by edge coverage,
  joining `source j` and `source (parent j)`, by `LinkMatches`) neither enters nor leaves, while the two
  faces of `p` are `source i₀ ∈ Sub` and `source (parent i₀) ∉ Sub` (`parent i₀ < i₀`).
  The count `mask.count true + 1 = faces` is not needed.
* `retained_faces_lt`: both faces of a retained edge are `< m.faces.length`.

No vertex labels are involved here; see `ConvexUnfolding.Nets.Guards.AcycGuard` for the transfer to the guard faces.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert.Acyc
open ConvexUnfolding.MaskAdapter

/-- A retained edge other than `p` joins the faces `f` and `g`. -/
def AdjX (m : Mesh) (mask : List Bool) (p : Nat) (f g : Nat) : Prop :=
  ∃ e, e < m.edges.length ∧ mask.getD e false = true ∧ e ≠ p ∧
    (((edgeAt m e).face0 = f ∧ (edgeAt m e).face1 = g) ∨ ((edgeAt m e).face0 = g ∧ (edgeAt m e).face1 = f))

/-- Reflexive–transitive closure. -/
inductive RT (R : Nat → Nat → Prop) : Nat → Nat → Prop
  | refl (a : Nat) : RT R a a
  | tail {a b c : Nat} : RT R a b → R b c → RT R a c

theorem adjX_symm {m : Mesh} {mask : List Bool} {p f g : Nat} (h : AdjX m mask p f g) : AdjX m mask p g f := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h
  exact ⟨e, h1, h2, h3, h4.symm⟩

theorem rt_trans {R : Nat → Nat → Prop} {a b c : Nat} (h1 : RT R a b) (h2 : RT R b c) : RT R a c := by
  induction h2 with
  | refl => exact h1
  | tail _ h ih => exact RT.tail ih h

theorem rt_symm {R : Nat → Nat → Prop} (hs : ∀ a b, R a b → R b a) {a b : Nat} (h : RT R a b) : RT R b a := by
  induction h with
  | refl => exact RT.refl _
  | tail _ h ih => exact rt_trans (RT.tail (RT.refl _) (hs _ _ h)) ih

/-- Visits whose parent chain passes through `i0`. -/
inductive Sub (r : List Visit) (n i0 : Nat) : Nat → Prop
  | base : Sub r n i0 i0
  | step (j : Nat) : 0 < j → j < n → Sub r n i0 (visitAt r j).parent → Sub r n i0 j

section Route
variable {m : Mesh} {mask : List Bool} {r : List Visit} (hr : RouteValid m mask r)
include hr

theorem rv_link {j : Nat} (h0 : 0 < j) (hj : j < r.length) :
    (visitAt r j).parent < j ∧ (visitAt r j).edge < m.edges.length ∧
      mask.getD (visitAt r j).edge false = true ∧
      Corresponds (edgeAt m (visitAt r j).edge) (visitAt r (visitAt r j).parent) (visitAt r j) :=
  hr.2.2.2.2.2.2.2.2.1 j h0 hj

theorem rv_inv {i : Nat} (hi : i < r.length) :
    (visitAt r i).source < m.faces.length ∧ sourceToOrder r (visitAt r i).source = i :=
  hr.2.2.2.2.2.2.1 i hi

theorem rv_cover {e : Nat} (he : e < m.edges.length) (hb : mask.getD e false = true) :
    ∃ i, 0 < i ∧ i < r.length ∧ (visitAt r i).edge = e :=
  hr.2.2.2.2.2.2.2.2.2 e he hb

theorem sub_ge {i0 j : Nat} (h : Sub r r.length i0 j) : i0 ≤ j := by
  induction h with
  | base => exact Nat.le_refl _
  | step j h0 hj _ ih => exact Nat.le_trans ih (Nat.le_of_lt (rv_link hr h0 hj).1)

omit hr in
theorem sub_iff {i0 j : Nat} (h0 : 0 < j) (hj : j < r.length) (hne : j ≠ i0) :
    Sub r r.length i0 j ↔ Sub r r.length i0 (visitAt r j).parent := by
  constructor
  · intro h
    cases h with
    | base => exact absurd rfl hne
    | step _ _ _ h => exact h
  · exact Sub.step j h0 hj

/-- The two faces of a retained edge are the sources of a visit and of its parent. -/
theorem retained_ends {e : Nat} (he : e < m.edges.length) (hb : mask.getD e false = true) :
    ∃ j, 0 < j ∧ j < r.length ∧ (visitAt r j).edge = e ∧
      (((edgeAt m e).face0 = (visitAt r (visitAt r j).parent).source ∧ (edgeAt m e).face1 = (visitAt r j).source) ∨
       ((edgeAt m e).face1 = (visitAt r (visitAt r j).parent).source ∧ (edgeAt m e).face0 = (visitAt r j).source)) := by
  obtain ⟨j, h0, hj, hje⟩ := rv_cover hr he hb
  obtain ⟨_, _, _, hc⟩ := rv_link hr h0 hj
  rw [hje] at hc
  refine ⟨j, h0, hj, hje, ?_⟩
  rcases hc with ⟨a, b, _⟩ | ⟨a, b, _⟩
  · exact Or.inl ⟨a, b⟩
  · exact Or.inr ⟨a, b⟩

theorem retained_faces_lt {e : Nat} (he : e < m.edges.length) (hb : mask.getD e false = true) :
    (edgeAt m e).face0 < m.faces.length ∧ (edgeAt m e).face1 < m.faces.length := by
  obtain ⟨j, h0, hj, _, h⟩ := retained_ends hr he hb
  have hp : (visitAt r j).parent < r.length := Nat.lt_trans (rv_link hr h0 hj).1 hj
  have a1 := (rv_inv hr hj).1
  have a2 := (rv_inv hr hp).1
  rcases h with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · rw [b1, b2]; exact ⟨a2, a1⟩
  · rw [b1, b2]; exact ⟨a1, a2⟩

/-- **Deleting a retained edge separates its two faces.** -/
theorem route_forest (p : Nat) (hp : p < m.edges.length) (hb : mask.getD p false = true) :
    ¬ RT (AdjX m mask p) (edgeAt m p).face0 (edgeAt m p).face1 := by
  intro hpath
  obtain ⟨i0, h00, hi0, hie, hends⟩ := retained_ends hr hp hb
  let FS : Nat → Prop := fun f => Sub r r.length i0 (sourceToOrder r f)
  -- every other retained edge preserves `FS`
  have hstep : ∀ f g, AdjX m mask p f g → (FS f ↔ FS g) := by
    intro f g ⟨e, he, heb, hep, hfg⟩
    obtain ⟨j, h0, hj, hje, h⟩ := retained_ends hr he heb
    have hji : j ≠ i0 := fun e' => hep (by rw [← hje, ← hie, e'])
    have hpj : (visitAt r j).parent < r.length := Nat.lt_trans (rv_link hr h0 hj).1 hj
    have s1 : sourceToOrder r (visitAt r j).source = j := (rv_inv hr hj).2
    have s2 : sourceToOrder r (visitAt r (visitAt r j).parent).source = (visitAt r j).parent :=
      (rv_inv hr hpj).2
    have key := sub_iff h0 hj hji
    show Sub r r.length i0 (sourceToOrder r f) ↔ Sub r r.length i0 (sourceToOrder r g)
    rcases hfg with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h with ⟨c, d⟩ | ⟨c, d⟩
    · rw [← a, ← b, c, d, s1, s2]; exact key.symm
    · rw [← a, ← b, c, d, s1, s2]; exact key
    · rw [← a, ← b, c, d, s1, s2]; exact key
    · rw [← a, ← b, c, d, s1, s2]; exact key.symm
  have hinv : ∀ a b, RT (AdjX m mask p) a b → (FS a ↔ FS b) := by
    intro a b h
    induction h with
    | refl => exact Iff.rfl
    | tail _ h ih => exact ih.trans (hstep _ _ h)
  have hpi : (visitAt r i0).parent < i0 := (rv_link hr h00 hi0).1
  have hpl : (visitAt r i0).parent < r.length := Nat.lt_trans hpi hi0
  have t1 : FS (visitAt r i0).source := by
    show Sub r r.length i0 (sourceToOrder r (visitAt r i0).source)
    rw [(rv_inv hr hi0).2]; exact Sub.base
  have t2 : ¬ FS (visitAt r (visitAt r i0).parent).source := by
    show ¬ Sub r r.length i0 (sourceToOrder r (visitAt r (visitAt r i0).parent).source)
    rw [(rv_inv hr hpl).2]
    intro h; have := sub_ge hr h; omega
  have hiff := hinv _ _ hpath
  rcases hends with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b] at hiff; exact t2 (hiff.2 t1)
  · rw [a, b] at hiff; exact t2 (hiff.1 t1)

end Route

/-- From the executed check. -/
theorem routeValid_of_check {m : Mesh} {mask : List Bool} (h : check m mask = true) :
    RouteValid m mask (traversal m mask) := by
  have h' : (checkMesh m && checkRoute m mask (traversal m mask) &&
      DeterministicTreeChecker.check (records m (traversal m mask))) = true := h
  simp only [Bool.and_eq_true] at h'
  exact (checkRoute_correct m mask _).1 h'.1.2

end ConvexUnfolding.SectionI.H1Cert.Acyc
