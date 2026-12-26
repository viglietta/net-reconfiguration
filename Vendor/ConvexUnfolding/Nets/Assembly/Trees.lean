module

public import ConvexUnfolding.Nets.Assembly.X1Hinge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Decode test D6 on the `tree_parts` groups, and order-independence of `tree_parts`

* `lowerRim_low`: the lower face of each of the six rims is a lower source-free face;
* **`hD6_of_decode`**: if `decode N e = true` and the lower `tree_parts` succeeds with groups
  `parts`, every group contains the lower face of exactly one rim. This is the hypothesis `hD6`
  of `layout_incid` / `pyHinge_eq`, carried over from `labels`/`roots` (decode
  test D6) to the `ufTreeParts` groups. In particular `CrossAssembly.partRim` never uses its
  fallback `rimEdge 0` on a decoded state (`partRim_found`);
* **`ufTreeParts_perm`**: `ufTreeParts` (failure included) is invariant under any permutation of
  the edge list (pairs inside the vertex set); the partition is the set of connected components;
* **`pyTrees`**: for any order `xs` of the retained non-port labels (Python iterates the frozenset
  `self.retained` in hash order; by `layout_incid` each label contributes its local pair `I0 x`),
  `ufTreeParts 1797 allList (xs.map I0) = ufTreeParts 1797 allList (selEdges N e allV)`, the
  partition used by `CrossAssembly.x1Of`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Ext.X1H

open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.ExteriorTest.LabelStable (labels_stable)

/-! ### The lower faces of the rims -/

theorem rims_data : (List.range 6).all (fun a => decide (extEdgesLit.idxOf (rimEdge a)<2697) && !isPortB (rimEdge a))=true := by
  decide +kernel

theorem lowerRim_low (N a : Nat) (ha : a<6) : 561≤lowerRim N a ∧ lowerRim N a<1797 := by
  have h := List.all_eq_true.mp rims_data a (List.mem_range.mpr ha)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨hx, hnp⟩ := h
  have hE : E0 (extEdgesLit.idxOf (rimEdge a))=rimEdge a := by
    rw [E0_eq]; rw [getD_lt _ (by have := lengths_ok.1; omega)]; exact List.getElem_idxOf _
  have hnp' : isPortB (E0 (extEdgesLit.idxOf (rimEdge a)))=false := by rw [hE]; exact hnp
  rw [lowerRim_of N _ a hx hnp' hE]
  obtain ⟨_, _, hr⟩ := inc_spec _ hx
  rcases hr with ⟨h, _⟩|⟨_, _, h2, _, h3, _⟩
  · rw [hnp'] at h; cases h
  · exact ⟨(h3 (isRim_of _ a ha hE)).2, h2⟩

/-! ### D6 on the groups -/

theorem sel_bounds (N : Nat) (e : List Bool) (V : Nat → Bool) (hV : ∀ q, V q=true → q<1797) :
    ∀ p, p∈selEdges N e V → p.1<1797 ∧ p.2<1797 ∧ V p.1=true ∧ V p.2=true := by
  intro p hp
  obtain ⟨_, _, _, _, _, rfl, h1, h2⟩ := sel_nonport N e V p hp
  exact ⟨hV _ h1, hV _ h2, h1, h2⟩

/-- **Decode test D6 on the `ufTreeParts` groups**: the hypothesis `hD6` of `layout_incid`. -/
theorem hD6_of_decode (N : Nat) (e : List Bool) (hd : decode N e=true) (parts : List (List Nat))
    (hparts : ufTreeParts 1797 lowerList (selEdges N e lowerV)=some parts) :
    ∀ part, part∈parts → ∃ a, a<6 ∧ lowerRim N a∈part ∧ ∀ a', a'<6 → lowerRim N a'∈part → a'=a := by
  have hV : ∀ q, lowerV q=true → q<1797 := by
    intro q h; simp only [lowerV, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  have hes := sel_bounds N e lowerV hV
  generalize hesd : selEdges N e lowerV=es at hes hparts
  unfold decode at hd
  simp only [Bool.and_eq_true, hesd] at hd
  obtain ⟨⟨⟨_, h6⟩, _⟩, _⟩ := hd
  obtain ⟨rep, hrun, hpg⟩ : ∃ rep, ufRun (List.range 1797) es=some rep ∧ parts=ufGroups lowerList rep := by
    unfold ufTreeParts at hparts
    obtain ⟨rep, h1, h2⟩ := Option.map_eq_some_iff.mp hparts
    exact ⟨rep, h1, h2.symm⟩
  have hJ := uf_some_inv 1797 es (fun p hp => ⟨(hes p hp).1, (hes p hp).2.1⟩) rep hrun
  have hlab := label_iff_reach 1797 es (fun p hp => ⟨(hes p hp).1, (hes p hp).2.1⟩)
  have hLl : ∀ v, v∈lowerList → v<1797 := fun v hv => ((mem_lowerList v).mp hv).2
  have hmin : minima (ufFind rep) lowerList=minima (labAt (labels 1797 es)) lowerList :=
    minima_congr _ _ _ (fun u v hu hv => by rw [hJ.2 u v (hLl u hu) (hLl v hv), hlab u v])
  have hroots := roots_eq_minima 1797 lowerV es hes
  intro part hpart
  rw [hpg] at hpart
  unfold ufGroups at hpart
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hpart
  have hmr : m∈roots 1797 lowerV (labels 1797 es) := by
    rw [hroots]; rw [hmin] at hm; exact hm
  have hmm : labAt (labels 1797 es) m=m := by
    have := (List.mem_filter.mp hmr).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have hmL : m∈lowerList := (List.mem_filter.mp hm).1
  have hone := List.all_eq_true.mp h6 m hmr
  simp only [beq_iff_eq] at hone
  -- membership of a rim face in the group of `m`
  have hiff : ∀ a, a<6 → (lowerRim N a∈lowerList.filter (fun g => ufFind rep g==ufFind rep m) ↔
      labAt (labels 1797 es) (lowerRim N a)=m) := by
    intro a ha
    have hlo := lowerRim_low N a ha
    have hrL : lowerRim N a∈lowerList := (mem_lowerList _).mpr hlo
    rw [List.mem_filter, beq_iff_eq, hJ.2 _ _ hlo.2 (hLl m hmL), ← hlab, hmm]
    exact ⟨fun h => h.2, fun h => ⟨hrL, h⟩⟩
  obtain ⟨a, hl⟩ := List.length_eq_one_iff.mp hone
  have ha : a∈(List.range 6).filter (fun a => labAt (labels 1797 es) (lowerRim N a)==m) := by rw [hl]; simp
  obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
  have ha6 := List.mem_range.mp ha1
  refine ⟨a, ha6, (hiff a ha6).mpr (by simpa using ha2), fun a' ha' hm' => ?_⟩
  have : a'∈(List.range 6).filter (fun a => labAt (labels 1797 es) (lowerRim N a)==m) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr ha', by simpa using (hiff a' ha').mp hm'⟩
  rw [hl] at this; simpa using this

/-- On a decoded state `partRim` finds the rim of every lower group (no fallback). -/
theorem partRim_found (N : Nat) (e : List Bool) (hd : decode N e=true) (parts : List (List Nat))
    (hparts : ufTreeParts 1797 lowerList (selEdges N e lowerV)=some parts) (part : List Nat) (hp : part∈parts) :
    ∃ a, a<6 ∧ partRim N part=rimEdge a ∧ lowerRim N a∈part := by
  obtain ⟨a, ha, hm, _⟩ := hD6_of_decode N e hd parts hparts part hp
  obtain ⟨k, hk, hr, hc⟩ := partRim_spec N part
  exact ⟨k, hk, hr, List.contains_iff_mem.mp (hc ⟨a, ha, List.contains_iff_mem.mpr hm⟩)⟩

/-! ### `tree_parts` does not depend on the order of the edges -/

theorem treeParts_perm (n : Nat) (V : Nat → Bool) (es es' : List (Nat × Nat))
    (hes : ∀ p, p∈es → p.1<n ∧ p.2<n ∧ V p.1=true ∧ V p.2=true) (hp : es.Perm es') :
    treeParts n V es=treeParts n V es' := by
  have hes' : ∀ p, p∈es' → p.1<n ∧ p.2<n ∧ V p.1=true ∧ V p.2=true := fun p h => hes p (hp.mem_iff.mpr h)
  have hA : Adj es=Adj es' := by funext u v; simp only [Adj, hp.mem_iff]
  have h2 : ∀ p, p∈es → p.1<n ∧ p.2<n := fun p h => ⟨(hes p h).1, (hes p h).2.1⟩
  have h2' : ∀ p, p∈es' → p.1<n ∧ p.2<n := fun p h => ⟨(hes' p h).1, (hes' p h).2.1⟩
  have hroots : roots n V (labels n es)=roots n V (labels n es') := by
    rw [roots_eq_minima n V es hes, roots_eq_minima n V es' hes']
    apply minima_congr
    intro u v hu hv
    have hu' := List.mem_range.mp (List.mem_filter.mp hu).1
    have hv' := List.mem_range.mp (List.mem_filter.mp hv).1
    rw [label_iff_reach n es h2 u v, label_iff_reach n es' h2' u v, hA]
  unfold treeParts
  simp only [labels_stable n es h2, labels_stable n es' h2', hroots, hp.length_eq]

/-- **`tree_parts` is invariant under permutations of the edge list** (forest test and partition). -/
theorem ufTreeParts_perm (n : Nat) (V : Nat → Bool) (es es' : List (Nat × Nat))
    (hes : ∀ p, p∈es → p.1<n ∧ p.2<n ∧ V p.1=true ∧ V p.2=true) (hp : es.Perm es') :
    ufTreeParts n ((List.range n).filter V) es=ufTreeParts n ((List.range n).filter V) es' := by
  have hes' : ∀ p, p∈es' → p.1<n ∧ p.2<n ∧ V p.1=true ∧ V p.2=true := fun p h => hes p (hp.mem_iff.mpr h)
  have hA : Adj es=Adj es' := by funext u v; simp only [Adj, hp.mem_iff]
  have ht := treeParts_perm n V es es' hes hp
  rw [treeParts_eq_uf n V es hes, treeParts_eq_uf n V es' hes'] at ht
  unfold ufTreeParts at ht ⊢
  cases h1 : ufRun (List.range n) es with
  | none =>
    cases h2 : ufRun (List.range n) es' with
    | none => rfl
    | some r' => rw [h1, h2] at ht; simp at ht
  | some r =>
    cases h2 : ufRun (List.range n) es' with
    | none => rw [h1, h2] at ht; simp at ht
    | some r' =>
      simp only [Option.map_some, Option.some.injEq]
      have hJ := uf_some_inv n es (fun p h => ⟨(hes p h).1, (hes p h).2.1⟩) r h1
      have hJ' := uf_some_inv n es' (fun p h => ⟨(hes' p h).1, (hes' p h).2.1⟩) r' h2
      have hc : ∀ u v, u∈(List.range n).filter V → v∈(List.range n).filter V →
          (ufFind r u=ufFind r v ↔ ufFind r' u=ufFind r' v) := by
        intro u v hu hv
        have hu' := List.mem_range.mp (List.mem_filter.mp hu).1
        have hv' := List.mem_range.mp (List.mem_filter.mp hv).1
        rw [hJ.2 u v hu' hv', hJ'.2 u v hu' hv', hA]
      unfold ufGroups
      rw [minima_congr _ _ _ hc]
      apply List.map_congr_left
      intro f hf
      have hfV := (List.mem_filter.mp hf).1
      apply List.filter_congr
      intro g hg
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact hc g f hg hfV

/-! ### The three trees of the layout -/

theorem filterMap_eq_map_filter {α β : Type} (f : α → Option β) (p : α → Bool) (g : α → β) :
    ∀ l : List α, (∀ x, x∈l → f x=if p x then some (g x) else none) → l.filterMap f=(l.filter p).map g
  | [], _ => rfl
  | x::l, h => by
    rw [List.filterMap_cons, h x (by simp), filterMap_eq_map_filter f p g l (fun y hy => h y (by simp [hy]))]
    cases hpx : p x <;> simp [hpx]

theorem isPortIdx_eq (N x : Nat) (hx : x<2697) : isPortIdx N x=isPortB (E0 x) := by
  cases hp : isPortB (E0 x)
  · exact isPortIdx_of_nonport N x hp
  · cases h : isPortIdx N x
    · rw [nonport_of_ne N x hx (isPortIdx_false N h)] at hp; cases hp
    · rfl

/-- The pairs of `tree_parts(range(1797), ...)` used by X1: the local pairs of the retained
non-port labels, in label order. -/
theorem selEdges_all (N : Nat) (e : List Bool) :
    selEdges N e allV=((List.range 2697).filter (fun x => bit e x && !isPortB (E0 x))).map I0 := by
  unfold selEdges
  apply filterMap_eq_map_filter
  intro x hx
  have hx' := List.mem_range.mp hx
  rw [isPortIdx_eq N x hx']
  cases hp : isPortB (E0 x)
  · obtain ⟨h1, _, hr⟩ := inc_spec x hx'
    have h2 : (I0 x).2<1797 := by
      rcases hr with ⟨h, _⟩|⟨_, _, h, _⟩
      · rw [hp] at h; cases h
      · exact h
    rw [locEnds_nonport N x hx' hp]
    simp [allV, h1, h2]
  · simp

/-- **Python's `tree_parts` of the layout, in any iteration order of `self.retained`**, equals the
partition used by `x1Of` (each retained label contributes its local pair, `layout_incid`). -/
theorem pyTrees (N : Nat) (e : List Bool) (xs : List Nat)
    (hxs : xs.Perm ((List.range 2697).filter (fun x => bit e x && !isPortB (E0 x)))) :
    ufTreeParts 1797 allList (xs.map I0)=ufTreeParts 1797 allList (selEdges N e allV) := by
  rw [selEdges_all]
  apply ufTreeParts_perm 1797 allV _ _ _ (hxs.map I0)
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
  have hm := List.mem_filter.mp (hxs.mem_iff.mp hx)
  have hx' := List.mem_range.mp hm.1
  have hnp : isPortB (E0 x)=false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm; exact hm.2.2
  obtain ⟨h1, _, hr⟩ := inc_spec x hx'
  have h2 : (I0 x).2<1797 := by
    rcases hr with ⟨h, _⟩|⟨_, _, h, _⟩
    · rw [hnp] at h; cases h
    · exact h
  simp [allV, h1, h2]

/-! ### Hinge source on decoded states, without hypotheses -/

theorem lower_parts_some (N : Nat) (e : List Bool) (hd : decode N e=true) :
    ∃ parts, ufTreeParts 1797 lowerList (selEdges N e lowerV)=some parts := by
  have hV : ∀ q, lowerV q=true → q<1797 := by
    intro q h; simp only [lowerV, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  have hes := sel_bounds N e lowerV hV
  unfold decode at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨_, h6⟩, _⟩, _⟩, _⟩ := hd
  simp only [beq_iff_eq] at h6
  rw [treeParts_eq_uf 1797 lowerV _ hes] at h6
  cases h : ufTreeParts 1797 ((List.range 1797).filter lowerV) (selEdges N e lowerV) with
  | none => rw [h] at h6; cases h6
  | some parts => exact ⟨parts, h⟩

/-- **On every decoded state** the layout incidence of each retained non-port hinge label is its
local face pair, and Python's `cap.E` entry is the Lean hinge. -/
theorem pyHinge_decoded (P : Nat → Q2) (N : Nat) (e : List Bool) (hd : decode N e=true)
    (x : Nat) (hx : x<2697) (hb : bit e x=true) (hnp : isPortB (E0 x)=false) :
    incid (layoutOf P N e).2.1 (hingeLab N e (layoutOf P N e) x)=[(I0 x).1, (I0 x).2] ∧
    pyHinge (layoutOf P N e) (hingeLab N e (layoutOf P N e) x)=
      some ((I0 x).1, (I0 x).2, hingeLab N e (layoutOf P N e) x) := by
  obtain ⟨parts, hparts⟩ := lower_parts_some N e hd
  have hD6 := hD6_of_decode N e hd parts hparts
  exact ⟨layout_incid P N e parts hparts x hx hb hnp (fun _ _ => hD6),
    pyHinge_eq P N e parts hparts x hx hb hnp (fun _ _ => hD6)⟩

end ConvexUnfolding.SectionI.Ext.X1H
