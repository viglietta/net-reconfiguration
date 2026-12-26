module

public import ConvexUnfolding.Nets.Guards.AcycMesh
public import ConvexUnfolding.Nets.Guards.H1Guard
public import ConvexUnfolding.Nets.Canonical.CheckSpec

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `hacyc`: the retained hinges inside a guard are acyclic, for every mask with a valid route

The label contract between `MaskAdapter`'s mesh and the labelled exterior is taken in the
existing named form **`CanB.RealisesLayout msh N (ExteriorCount.layout N)`** (CANB,
`ConvexUnfolding.Nets.Canonical.CheckSpec`; the interface's `layoutOf x = ExteriorCount.layout (srcN x)`): up to a face
renumbering `π`/`ρ`, the mesh edge at sorted label position `extPos N x` joins the layout faces
`extEnds N x`. This is the same contract that FIB's `Kmask` presupposes (edge order = `fullLabels N`)
and the one CANB's `check_spec_body` takes; it is **not** discharged here.

Proved (axioms `propext`, `Classical.choice`, `Quot.sound` only):
* `common_edge`: two distinct faces of `extFaces N` sharing two distinct vertices `u, v` share the
  exterior label `x` with `fullLabels N` value `(min u v, max u v)` at `extPos N x`, and
  `extEnds N x` joins their layout numbers `idxOf + 2N+1`;
* **`ext_forest`**: under `RealisesLayout` and `RouteValid msh m r`, for every set `T` of faces of
  `extFaces N`, `Dual.Forest mem3 (KeptM N m) T` (deleting a retained hinge separates its two faces),
  by mapping label paths to mesh paths and `route_forest`;
* **`guardAcyclic_of_route`**, `guardAcyclic_of_check`: `GuardAcyclic N m j` for every `j`;
* **`h1GuardSpec_of_layout`**: H1D's `h1GuardSpec_of` with its `hacyc` input replaced by the layout
  contract (`hU`, `hE`, `hH` stay named hypotheses).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.H1Cert.Acyc
open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.H1Cert ConvexUnfolding.SectionI.H1Cert.Dual
open ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionC

/-- Layout number of a face of `extFaces N`. -/
def lnum (N : Nat) (f : Nat × Nat × Nat) : Nat := (ExteriorMesh.extFaces N).idxOf f + (2 * N + 1)

theorem extFaces_length (N : Nat) : (ExteriorMesh.extFaces N).length = 1797 := by
  unfold ExteriorMesh.extFaces; rw [List.length_map]; exact ExteriorMesh.lengths_ok.2.2.1

theorem face_pos (N : Nat) {f : Nat × Nat × Nat} (hf : f ∈ ExteriorMesh.extFaces N) :
    (ExteriorMesh.extFaces N).idxOf f < 1797 ∧
      f = HistoryPlan.mapLabels (ExteriorMesh.sh N) (ExteriorMesh.F0 ((ExteriorMesh.extFaces N).idxOf f)) := by
  have hl := List.idxOf_lt_length_iff.2 hf
  rw [extFaces_length] at hl
  refine ⟨hl, ?_⟩
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hf)
  have hl0 : (ExteriorMesh.extFaces N).idxOf f < ExteriorMesh.extFaces0.length := by
    rw [ExteriorMesh.lengths_ok.2.2.1]; exact hl
  unfold ExteriorMesh.F0
  rw [ExteriorMesh.getD_lt _ hl0]
  conv => lhs; rw [← h1]
  unfold ExteriorMesh.extFaces
  rw [List.getElem_map]
  rfl

theorem mem3_shift {N : Nat} {t : Nat × Nat × Nat} {w : Nat}
    (h : mem3 (HistoryPlan.mapLabels (ExteriorMesh.sh N) t) w) :
    ∃ a, ConvexUnfolding.SectionG.SourcePatchLabels.Corner a t ∧ w = ExteriorMesh.sh N a := by
  rcases h with h | h | h
  · exact ⟨t.1, Or.inl rfl, h⟩
  · exact ⟨t.2.1, Or.inr (Or.inl rfl), h⟩
  · exact ⟨t.2.2, Or.inr (Or.inr rfl), h⟩

theorem hasEdge_edgeOf {t : Nat × Nat × Nat} {a b : Nat} (hab : a ≠ b)
    (ha : ConvexUnfolding.SectionG.SourcePatchLabels.Corner a t)
    (hb : ConvexUnfolding.SectionG.SourcePatchLabels.Corner b t) :
    ExteriorMesh.hasEdge t (ExteriorMesh.edgeOf a b) = true := by
  unfold ExteriorMesh.edgeOf
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]
    exact ExteriorMesh.hasEdge_of_corner t a b h ha hb
  · rw [Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h)]
    exact ExteriorMesh.hasEdge_of_corner t b a h hb ha

theorem fullLabels_extPos (N x : Nat) (hx : x < 2697) :
    (ExteriorMesh.fullLabels N).getD (ExteriorMesh.extPos N x) (0, 0) = (ExteriorMesh.extEdges N).getD x (0, 0) ∧
      ExteriorMesh.extPos N x < (ExteriorMesh.fullLabels N).length := by
  have hmem : (ExteriorMesh.extEdges N).getD x (0, 0) ∈ ExteriorMesh.fullLabels N := by
    apply (ExteriorMesh.fullLabels_perm N).mem_iff.2
    apply List.mem_append_left
    rw [ExteriorMesh.getD_lt _ (by rw [ExteriorMesh.extEdges_length]; exact hx)]
    exact List.getElem_mem _
  have hl := List.idxOf_lt_length_iff.2 hmem
  refine ⟨?_, hl⟩
  unfold ExteriorMesh.extPos
  rw [ExteriorMesh.getD_lt _ hl]
  exact List.getElem_idxOf hl

/-- **Two distinct faces sharing two vertices share an exterior label.** -/
theorem common_edge (N : Nat) {f g : Nat × Nat × Nat} (hf : f ∈ ExteriorMesh.extFaces N)
    (hg : g ∈ ExteriorMesh.extFaces N) (hfg : f ≠ g) {u v : Nat} (huv : u ≠ v) (h1 : mem3 f u)
    (h2 : mem3 f v) (h3 : mem3 g u) (h4 : mem3 g v) :
    ∃ x, x < 2697 ∧ (ExteriorMesh.fullLabels N).getD (ExteriorMesh.extPos N x) (0, 0) = (min u v, max u v) ∧
      ExteriorMesh.extPos N x < (ExteriorMesh.fullLabels N).length ∧
      Joins (ExteriorMesh.extEnds N x) (lnum N f) (lnum N g) := by
  obtain ⟨qf, ef⟩ := face_pos N hf
  obtain ⟨qg, eg⟩ := face_pos N hg
  generalize hQf : (ExteriorMesh.extFaces N).idxOf f = Qf at qf ef
  generalize hQg : (ExteriorMesh.extFaces N).idxOf g = Qg at qg eg
  have hne : Qf ≠ Qg := fun e => hfg (by rw [ef, eg, e])
  rw [ef] at h1 h2; rw [eg] at h3 h4
  obtain ⟨a, ha, rfl⟩ := mem3_shift h1
  obtain ⟨b, hb, rfl⟩ := mem3_shift h2
  obtain ⟨a', ha', ea⟩ := mem3_shift h3
  obtain ⟨b', hb', eb⟩ := mem3_shift h4
  rw [← ExteriorMesh.sh_eq.1 ea] at ha'
  rw [← ExteriorMesh.sh_eq.1 eb] at hb'
  have hab : a ≠ b := fun e => huv (by rw [e])
  obtain ⟨x, hx, hex, hxq⟩ := ExteriorMesh.face_spec Qf qf _ (hasEdge_edgeOf hab ha hb)
  have hqg : ExteriorMesh.hasEdge (ExteriorMesh.F0 Qg) (ExteriorMesh.E0 x) = true := by
    rw [hex]; exact hasEdge_edgeOf hab ha' hb'
  have hqf : ExteriorMesh.hasEdge (ExteriorMesh.F0 Qf) (ExteriorMesh.E0 x) = true := by
    rw [hex]; exact hasEdge_edgeOf hab ha hb
  have m1 := (ExteriorMesh.mem_incid0 _ Qf).2 ⟨qf, hqf⟩
  have m2 := (ExteriorMesh.mem_incid0 _ Qg).2 ⟨qg, hqg⟩
  rw [ExteriorMesh.incid0_exact x hx] at m1 m2
  refine ⟨x, hx, ?_, (fullLabels_extPos N x hx).2, ?_⟩
  · rw [(fullLabels_extPos N x hx).1, ExteriorMesh.extEdges_getD N x hx, hex, ← ExteriorMesh.edgeOf_shift]
    rfl
  · cases hp : ExteriorMesh.isPortB (ExteriorMesh.E0 x)
    · rw [hp] at m1 m2
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at m1 m2
      rw [ExteriorMesh.extEnds_nonport N x hx hp]
      unfold lnum Joins
      rw [hQf, hQg]
      dsimp only
      omega
    · rw [hp] at m1 m2
      simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at m1 m2
      exact absurd (m1.trans m2.symm) hne

section Transfer
variable {msh : Mesh} {N : Nat} {m : List Bool} {r : List Visit}

/-- A retained hinge shared by two distinct exterior faces is a retained mesh edge joining their mesh
faces `ρ (lnum N ·)`. -/
theorem mesh_edge (hr : RouteValid msh m r) (π ρ : Nat → Nat)
    (hπ : ∀ f, f < msh.faces.length → π f < msh.faces.length ∧ ρ (π f) = f)
    (hxJ : ∀ x, x < 2697 → Joins (ExteriorMesh.extEnds N x)
      (π (edgeAt msh (ExteriorMesh.extPos N x)).face0) (π (edgeAt msh (ExteriorMesh.extPos N x)).face1))
    (hE : msh.edges.length = 2697 + 3 * N)
    {f g : Nat × Nat × Nat} (hf : f ∈ ExteriorMesh.extFaces N) (hg : g ∈ ExteriorMesh.extFaces N)
    (hfg : f ≠ g) {u v : Nat} (huv : u ≠ v) (h1 : mem3 f u) (h2 : mem3 f v) (h3 : mem3 g u)
    (h4 : mem3 g v) (hk : KeptM N m u v) :
    ∃ p, p < msh.edges.length ∧ m.getD p false = true ∧
      (ExteriorMesh.fullLabels N).getD p (0, 0) = (min u v, max u v) ∧
      (((edgeAt msh p).face0 = ρ (lnum N f) ∧ (edgeAt msh p).face1 = ρ (lnum N g)) ∨
       ((edgeAt msh p).face0 = ρ (lnum N g) ∧ (edgeAt msh p).face1 = ρ (lnum N f))) := by
  obtain ⟨x, hx, hlab, hpl, hj⟩ := common_edge N hf hg hfg huv h1 h2 h3 h4
  obtain ⟨p, hp, hl, hb⟩ := hk
  have e : p = ExteriorMesh.extPos N x :=
    (List.Nodup.getD_inj hp hpl (Fib.MC.fullLabels_nodup N)).1 (hl.trans hlab.symm)
  subst e
  have hpe : ExteriorMesh.extPos N x < msh.edges.length := by
    rw [hE, ← ExteriorMesh.fullLabels_length]; exact hpl
  have hb' : m.getD (ExteriorMesh.extPos N x) false = true := hb
  refine ⟨_, hpe, hb', hl, ?_⟩
  obtain ⟨l0, l1⟩ := retained_faces_lt hr hpe hb'
  have b0 := (hπ _ l0).2
  have b1 := (hπ _ l1).2
  rcases CanB.joins_same (hxJ x hx) hj with ⟨c, d⟩ | ⟨c, d⟩
  · rw [c] at b0; rw [d] at b1
    exact Or.inl ⟨b0.symm, b1.symm⟩
  · rw [c] at b0; rw [d] at b1
    exact Or.inr ⟨b0.symm, b1.symm⟩

/-- **Acyclicity of the retained hinges on any set of exterior faces.** -/
theorem ext_forest (hR : CanB.RealisesLayout msh N (ExteriorCount.layout N)) (hr : RouteValid msh m r)
    (T : Nat × Nat × Nat → Prop) (hT : ∀ f, T f → f ∈ ExteriorMesh.extFaces N) :
    Forest mem3 (KeptM N m) T := by
  obtain ⟨_, hE, π, ρ, hπ, _, hxJ, _⟩ := hR
  have hE' : msh.edges.length = 2697 + 3 * N := hE
  have hxJ' : ∀ x, x < 2697 → Joins (ExteriorMesh.extEnds N x)
      (π (edgeAt msh (ExteriorMesh.extPos N x)).face0) (π (edgeAt msh (ExteriorMesh.extPos N x)).face1) :=
    fun x hx => hxJ x hx
  intro f g u v hf hg hfg huv h1 h2 h3 h4 hk hreach
  obtain ⟨p, hp, hb, hl, hends⟩ := mesh_edge hr π ρ hπ hxJ' hE' (hT f hf) (hT g hg) hfg huv h1 h2 h3 h4 hk
  have hpath : ∀ h, Reach mem3 (delE (KeptM N m) u v) T f h →
      RT (AdjX msh m p) (ρ (lnum N f)) (ρ (lnum N h)) := by
    intro h hrh
    induction hrh with
    | refl => exact RT.refl _
    | tail _ ha ih =>
      obtain ⟨hg', hh', hne, u', v', huv', a1, a2, a3, a4, hk', n1, n2⟩ := ha
      obtain ⟨p', hp', hb', hl', hends'⟩ :=
        mesh_edge hr π ρ hπ hxJ' hE' (hT _ hg') (hT _ hh') hne huv' a1 a2 a3 a4 hk'
      refine RT.tail ih ⟨p', hp', hb', fun e => ?_, hends'⟩
      subst e
      rw [hl] at hl'
      simp only [Prod.mk.injEq] at hl'
      omega
  have hP := hpath g hreach
  rcases hends with ⟨c, d⟩ | ⟨c, d⟩
  · exact route_forest hr p hp hb (by rw [c, d]; exact hP)
  · exact route_forest hr p hp hb (by rw [c, d]; exact rt_symm (fun _ _ => adjX_symm) hP)

/-- **`hacyc` for one mesh.** -/
theorem guardAcyclic_of_route (hR : CanB.RealisesLayout msh N (ExteriorCount.layout N))
    (hr : RouteValid msh m r) (j : Nat) : GuardAcyclic N m j :=
  ext_forest hR hr _ (fun _ h => List.mem_of_mem_drop (List.mem_of_mem_take h))

theorem guardAcyclic_of_check (hR : CanB.RealisesLayout msh N (ExteriorCount.layout N))
    (hc : check msh m = true) (j : Nat) : GuardAcyclic N m j :=
  guardAcyclic_of_route hR (routeValid_of_check hc) j

end Transfer

/-- **`H1GuardSpec` with `hacyc` discharged by the layout contract.** -/
theorem h1GuardSpec_of_layout (meshOf : List Bool → Mesh) (srcN : List Bool → Nat)
    (Acc : List Bool → Prop)
    (hR : ∀ x, Acc x → CanB.RealisesLayout (meshOf x) (srcN x) (ExteriorCount.layout (srcN x)))
    (hU : ∀ x, Acc x → ∀ m, check (meshOf x) m = true →
      ∃ X : Nat → ConvexUnfolding.TriangleSemantics.Triangle Rat,
        ConvexUnfolding.SectionI.TheoremT.MaskUnfolding (meshOf x) m X)
    (hE : ∀ x, Acc x → ∀ m (X : Nat → ConvexUnfolding.TriangleSemantics.Triangle Rat), check (meshOf x) m = true →
      ConvexUnfolding.SectionI.TheoremT.MaskUnfolding (meshOf x) m X → ∀ j, j < 13 → ∀ par, IsRimForest par →
      GuardCut (srcN x) m j par → ∀ t, t ∈ edgeTags → EdgeFires par t → CutWitness (meshOf x) X)
    (hH : ∀ x, Acc x → ∀ m (X : Nat → ConvexUnfolding.TriangleSemantics.Triangle Rat), check (meshOf x) m = true →
      ConvexUnfolding.SectionI.TheoremT.MaskUnfolding (meshOf x) m X → ∀ j, j < 13 → ∀ par, IsRimForest par →
      GuardCut (srcN x) m j par → ∀ t, t ∈ hubTags → HubFires par t →
      ConvexUnfolding.SectionI.TheoremT.OverlapWitness (meshOf x).faces.length X) :
    H1GuardSpec meshOf srcN Acc :=
  h1GuardSpec_of meshOf srcN Acc hU (fun x hx _ hc j _ => guardAcyclic_of_check (hR x hx) hc j) hE hH

end ConvexUnfolding.SectionI.H1Cert.Acyc
