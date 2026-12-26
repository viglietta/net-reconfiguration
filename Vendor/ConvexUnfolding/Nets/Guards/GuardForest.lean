module

public import ConvexUnfolding.Nets.Guards.TemplateForest
public import ConvexUnfolding.Nets.Exterior.ExteriorMesh

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Lemma H2.1 on the 13 guard disks of the mesh, and the combinatorial core of H1 per guard

The labelled exterior mesh with `N` sources is the `ExteriorMesh.extFaces N`
(= `extFaces0` relabelled by `sh N`). Guard `j < 13` occupies the
137 consecutive faces `guardFaces N j` starting at position `guardOff j`
(`0, 144, 287, 424, 562, 700, 837, 974, 1111, 1248, 1385, 1523, 1660`).

Proved here (axioms `propext`, `Classical.choice`, `Quot.sound` only):
* `guard_check` (one `decide +kernel` over the 13 guards): the block of guard `j` in `extFaces0` is,
  face by face, the image of `templateFaces` under `guardVertex (guards[j])` (second and third corner
  swapped when the guard is negative), and `guardVertex (guards[j])` is injective on `0 … 70`;
* `guardFaces_eq`, `guard_relabel`: for every `N`, the guard faces are the template faces relabelled
  by `guardLabel N j = sh N ∘ guardVertex (guards[j])`, an injective relabelling (`Dual.Relabel`);
* **`guard_rimForest`** (Lemma H2.1 on a guard disk): if a symmetric kept-hinge relation `Kp` on mesh
  labels connects the 137 faces of guard `j` through hinges inside the guard (`Conn`) without a cycle
  (`Forest`), then there is a rim forest `par` of the template such that, for template vertices
  `x, y < 71`, `{guardLabel x, guardLabel y}` is an interior cut edge of the guard iff `{x,y}` is a
  parent edge `{z, par z}`; and **`par` fires a frozen edge or hub tag** (`rimForest_tag`);
* `guard_ie_label`: every interior edge of a guard joins two relabelled template vertices.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.H1Cert.Dual
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionH.CountingExterior

/-- The guard spec number `j`. -/
def guardSpec (j : Nat) : FixedGuardData.GuardSpec := FixedGuardData.guards.getD j FixedGuardData.guard0

/-- Position of the first face of guard `j` in `ExteriorMesh.extFaces0`. -/
def guardOff (j : Nat) : Nat :=
  [0, 144, 287, 424, 562, 700, 837, 974, 1111, 1248, 1385, 1523, 1660].getD j 0

/-- A template face as a face of the guard `g` (orientation as in the mesh). -/
def guardImg (g : FixedGuardData.GuardSpec) (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if g.negative then
    (FixedGuardData.guardVertex g t.1, FixedGuardData.guardVertex g t.2.2, FixedGuardData.guardVertex g t.2.1)
  else
    (FixedGuardData.guardVertex g t.1, FixedGuardData.guardVertex g t.2.1, FixedGuardData.guardVertex g t.2.2)

/-- The 137 faces of guard `j` in the mesh with `N` sources. -/
def guardFaces (N j : Nat) : List (Nat × Nat × Nat) := ((ExteriorMesh.extFaces N).drop (guardOff j)).take 137

/-- Mesh label of the template vertex `v` in guard `j` (mesh with `N` sources). -/
def guardLabel (N j v : Nat) : Nat := ExteriorMesh.sh N (FixedGuardData.guardVertex (guardSpec j) v)

/-- Boolean equality of triple lists. -/
def teqL : List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Bool
  | [], [] => true
  | s :: l, t :: l' => teq s t && teqL l l'
  | _, _ => false

theorem teqL_eq : ∀ l l' : List (Nat × Nat × Nat), teqL l l' = true → l = l'
  | [], [], _ => rfl
  | s :: l, t :: l', h => by
    simp only [teqL, Bool.and_eq_true] at h
    rw [(teq_iff s t).1 h.1, teqL_eq l l' h.2]
  | [], _ :: _, h => by simp [teqL] at h
  | _ :: _, [], h => by simp [teqL] at h

/-- **The guard blocks of the mesh are relabelled templates** (13 guards, one kernel check). -/
theorem guard_check : (List.range 13).all (fun j =>
    teqL ((ExteriorMesh.extFaces0.drop (guardOff j)).take 137) (templateFaces.map (guardImg (guardSpec j))) &&
    (List.range 71).all (fun u => (List.range 71).all (fun v =>
      !(FixedGuardData.guardVertex (guardSpec j) u == FixedGuardData.guardVertex (guardSpec j) v) ||
        u == v))) = true := by
  decide +kernel

theorem guard_slice (j : Nat) (hj : j < 13) :
    (ExteriorMesh.extFaces0.drop (guardOff j)).take 137 = templateFaces.map (guardImg (guardSpec j)) := by
  have h := (List.all_eq_true.1 guard_check) j (List.mem_range.2 hj)
  simp only [Bool.and_eq_true] at h
  exact teqL_eq _ _ h.1

theorem guardVertex_inj (j : Nat) (hj : j < 13) {u v : Nat} (hu : u < 71) (hv : v < 71)
    (h : FixedGuardData.guardVertex (guardSpec j) u = FixedGuardData.guardVertex (guardSpec j) v) :
    u = v := by
  have hc := (List.all_eq_true.1 guard_check) j (List.mem_range.2 hj)
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  have := hc.2 u hu v hv
  rw [h] at this
  simpa using this

theorem guardFaces_eq (N j : Nat) (hj : j < 13) :
    guardFaces N j = templateFaces.map (fun t => HistoryPlan.mapLabels (ExteriorMesh.sh N) (guardImg (guardSpec j) t)) := by
  have e : guardFaces N j =
      ((ExteriorMesh.extFaces0.map (HistoryPlan.mapLabels (ExteriorMesh.sh N))).drop (guardOff j)).take 137 := rfl
  rw [e, ← List.map_drop, ← List.map_take, guard_slice j hj, List.map_map]
  rfl

theorem mem3_map3 (f : Nat → Nat) (x y z w : Nat) :
    mem3 (HistoryPlan.mapLabels f (x, y, z)) w ↔ w = f x ∨ w = f y ∨ w = f z := Iff.rfl

theorem mem3_img (N j : Nat) (t : Nat × Nat × Nat) (w : Nat) :
    mem3 (HistoryPlan.mapLabels (ExteriorMesh.sh N) (guardImg (guardSpec j) t)) w ↔
      ∃ u, mem3 t u ∧ guardLabel N j u = w := by
  unfold guardImg guardLabel
  split
  · rw [mem3_map3]
    constructor
    · rintro (h | h | h)
      · exact ⟨t.1, Or.inl rfl, h.symm⟩
      · exact ⟨t.2.2, Or.inr (Or.inr rfl), h.symm⟩
      · exact ⟨t.2.1, Or.inr (Or.inl rfl), h.symm⟩
    · rintro ⟨u, hu, rfl⟩
      rcases hu with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  · rw [mem3_map3]
    constructor
    · rintro (h | h | h)
      · exact ⟨t.1, Or.inl rfl, h.symm⟩
      · exact ⟨t.2.1, Or.inr (Or.inl rfl), h.symm⟩
      · exact ⟨t.2.2, Or.inr (Or.inr rfl), h.symm⟩
    · rintro ⟨u, hu, rfl⟩
      rcases hu with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

theorem guardLabel_inj (N j : Nat) (hj : j < 13) {u v : Nat} (hu : u < 71) (hv : v < 71)
    (h : guardLabel N j u = guardLabel N j v) : u = v :=
  guardVertex_inj j hj hu hv (ExteriorMesh.sh_eq.1 h)

/-- The guard faces are the template faces relabelled injectively by `guardLabel N j`. -/
theorem guard_relabel (N j : Nat) (hj : j < 13) :
    Relabel mem3 mem3 71 (guardLabel N j) (· ∈ templateFaces) (· ∈ guardFaces N j) := by
  refine ⟨fun u v hu hv h => guardLabel_inj N j hj hu hv h, fun t ht => ?_, fun s hs => ?_,
    fun s s' hs hs' he => ?_⟩
  · refine ⟨_, ?_, fun w => mem3_img N j t w⟩
    show _ ∈ guardFaces N j
    rw [guardFaces_eq N j hj]; exact List.mem_map.2 ⟨t, ht, rfl⟩
  · have hs2 : s ∈ guardFaces N j := hs
    rw [guardFaces_eq N j hj] at hs2
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs2
    exact ⟨t, ht, fun w => mem3_img N j t w⟩
  · have hs2 : s ∈ guardFaces N j := hs
    have hs2' : s' ∈ guardFaces N j := hs'
    rw [guardFaces_eq N j hj] at hs2 hs2'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs2
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hs2'
    have hV := template_good.1
    have back : ∀ a b : Nat × Nat × Nat, a ∈ templateFaces → b ∈ templateFaces →
        (∀ w, mem3 (HistoryPlan.mapLabels (ExteriorMesh.sh N) (guardImg (guardSpec j) a)) w ↔
          mem3 (HistoryPlan.mapLabels (ExteriorMesh.sh N) (guardImg (guardSpec j) b)) w) →
        ∀ u, mem3 a u → mem3 b u := by
      intro a b ha hb hab u hu
      obtain ⟨u', hu', e⟩ := (mem3_img N j b _).1 ((hab _).1 ((mem3_img N j a _).2 ⟨u, hu, rfl⟩))
      rw [← guardLabel_inj N j hj (hV b u' hb hu') (hV a u ha hu) e]; exact hu'
    have : t = t' := template_good.2.1 t t' ht ht'
      (fun u => ⟨back t t' ht ht' he u, back t' t ht' ht (fun w => (he w).symm) u⟩)
    rw [this]

/-- Every interior edge of a guard joins two relabelled template vertices. -/
theorem guard_ie_label (N j : Nat) (hj : j < 13) {p q : Nat}
    (h : IntEdge mem3 (· ∈ guardFaces N j) p q) :
    ∃ x y, x < 71 ∧ y < 71 ∧ p = guardLabel N j x ∧ q = guardLabel N j y := by
  obtain ⟨_, s, _, hs, _, _, h1, h2, _, _⟩ := h
  obtain ⟨x, hx, ex⟩ := relabel_vert template_good (guard_relabel N j hj) hs h1
  obtain ⟨y, hy, ey⟩ := relabel_vert template_good (guard_relabel N j hj) hs h2
  exact ⟨x, y, hx, hy, ex.symm, ey.symm⟩

/-- **Lemma H2.1 on guard `j`, and the combinatorial core of H1.** If the kept hinges `Kp` (a
symmetric relation on mesh labels) connect the 137 faces of guard `j` through hinges inside the guard,
without a cycle, then there is a rim forest `par` of the template whose parent edges are exactly the
interior cut edges of the guard (read through `guardLabel N j`), and `par` fires a frozen tag. -/
theorem guard_rimForest (N j : Nat) (hj : j < 13) (Kp : Nat → Nat → Prop) (hS : Symm Kp)
    (hc : Conn mem3 Kp (· ∈ guardFaces N j)) (hF : Forest mem3 Kp (· ∈ guardFaces N j)) :
    ∃ par : Nat → Nat, IsRimForest par ∧
      (∀ x y, x < 71 → y < 71 →
        ((IntEdge mem3 (· ∈ guardFaces N j) (guardLabel N j x) (guardLabel N j y) ∧
            ¬ Kp (guardLabel N j x) (guardLabel N j y)) ↔
          ((IsHelper x ∧ par x = y) ∨ (IsHelper y ∧ par y = x)))) ∧
      ((∃ t, t ∈ edgeTags ∧ par t.1 = t.2.1 ∧ (∀ z ∈ members t.2.2.1 t.1, Anc par t.1 z) ∧
          (∀ z ∈ members t.2.2.2 t.1, ¬ Anc par t.1 z)) ∨
        (∃ t, t ∈ hubTags ∧ arcB (par 3) = !(t.1 == 1) ∧ (∀ z ∈ members t.2.1 3, Sec par t.1 z) ∧
          (∀ z ∈ members t.2.2 3, ¬ Sec par t.1 z))) := by
  have R := guard_relabel N j hj
  have hG := template_good
  obtain ⟨par, hR, h1, h2⟩ := template_rimForest (fun u v => Kp (guardLabel N j u) (guardLabel N j v))
    (fun _ _ h => hS _ _ h) (transfer_conn hG R hc) (transfer_forest hG R hF)
  refine ⟨par, hR, fun x y hx hy => ⟨fun ⟨hie, hk⟩ => h2 x y ((transfer_ie hG R hx hy).1 hie) hk,
    fun hp => ?_⟩, rimForest_tag par hR⟩
  rcases hp with ⟨hz, e⟩ | ⟨hz, e⟩
  · obtain ⟨hie, hk⟩ := h1 x hz
    rw [e] at hie hk
    exact ⟨(transfer_ie hG R hx hy).2 hie, hk⟩
  · obtain ⟨hie, hk⟩ := h1 y hz
    rw [e] at hie hk
    exact ⟨(transfer_ie hG R hx hy).2 (ie_symm hie), fun h => hk (hS _ _ h)⟩

end ConvexUnfolding.SectionI.H1Cert
