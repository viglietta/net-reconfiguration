module

public import ConvexUnfolding.Nets.Fibers.ScoreSplit
public import ConvexUnfolding.Nets.Fibers.SourcePlacementFacts

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The source part of the score at a root (AMB Lemma 4.4, sources)

Proved (every `N`, every compression `L`):

* **Star reindexing** (`curv_src_lsum`, `kap_source`). For a source `z = 285 + i`, `i < N`, the scan `DirectedSourceCorners.curvature (fullLabels N) z grad` is `some` of FIB's gradient
  form `Σ_{w ∈ srcNb N i} det(g_{lf w z}, g_{lf z w})/2`, for any face map `lf` that sends every
  directed edge at `z` of an incident face `f` to the face index `fid f`, and any `g` with
  `g (fid f) = grad f`. The star is `Cyclic`. With `Hol.kap_gradient` (its hypotheses `hsq`, `hdec`,
  `hg` are the first-order field statement on the star, a named parameter) the geometric curvature
  `kap pos u lf z (srcNb N i)` is the `i`-th entry of `ActualSourceCurvatures.curvatureList`.
  The star types: interior `[prev, X_0, z+1, X_1]` and terminal `[prev, X_0, X_1]`, with
  `prev = X_2 = 2` for `i = 0` (`incident_src`).
* **Placement** (`sourceHeights_fst`, `sample_y`): the `i`-th sample of the source
  heights has abscissa-free coordinate `literalSourceY N T L i` (the `y` of `Place`).
* **Source part of the score, roots `X_0`, `X_1`** (`source_part`): if every owned source
  (selector `sel`) lies in the descendant list `S`, the sources sit at `(1/2, y_i)` with
  `|y_i − O_y| ≤ 10^-6`, their curvatures are the nonnegative `ks`, `e·D_c > 1/32` and `|e_y| < 1`,
  then `Σ_{z ∈ S, source} κ_z e·(p_c − p_z) ≤ −eD·selSum sel ks − e_y·selMoment O_y sel ps ks`
  (non-owned sources in `S` only lower the sum).
* **Root `X_2`** (`source_part2`): for `p_c = (1/2, Y)` with `O_y < Y`, `e·D_2 > 0` and all sources
  below `O`, one source `285 + i₀ ∈ S` gives `Σ_{z ∈ S, source} … ≤ −κ_{i₀}·eD`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.SSrc

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionC.HistoryPlan (Labels)
open ConvexUnfolding.SectionC.SourceFanGeometry (Gradient)
open ConvexUnfolding.SectionD.SourceIncidence ConvexUnfolding.SectionD.DirectedSourceCorners
open ConvexUnfolding.SectionD.SourceReferenceSplice (fullLabels)
open ConvexUnfolding.SectionD.FullSourceNeighborhood (full_stars_incident)

/-! ## 1. The source stars -/

/-- The predecessor of source `i` on the chain: `X_2 = 2` for `i = 0`, else `285 + i − 1`. -/
def srcPrev (i : Nat) : Nat := if i = 0 then 2 else 284 + i

/-- Counterclockwise neighbour list of the source `285 + i` (interior or terminal). -/
def srcNb (N i : Nat) : List Nat :=
  if i + 1 < N then [srcPrev i, 0, 286 + i, 1] else [srcPrev i, 0, 1]

theorem stars_mem : ∀ (n prev next i : Nat), i < n →
    (next + i, currentStar (if i = 0 then prev else next + i - 1) (next + i) (n - 1 - i)) ∈ stars prev next n
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, prev, next, 0, _ => by
    simp only [stars, Nat.add_zero, ite_true, Nat.add_sub_cancel, Nat.sub_zero]
    exact List.mem_cons_self
  | n+1, prev, next, j+1, h => by
    have ih := stars_mem n next (next+1) j (by omega)
    have e1 : next + 1 + j = next + (j+1) := by omega
    have e3 : n - 1 - j = n + 1 - 1 - (j+1) := by omega
    rw [e1, e3] at ih
    have e2 : (if j = 0 then next else next + (j+1) - 1) = next + (j+1) - 1 := by split <;> omega
    rw [e2] at ih
    simp only [stars, show (j+1 = 0) = False from by simp, ite_false]
    exact List.mem_cons_of_mem _ ih

/-- The incident faces of a source in the full label list. -/
theorem incident_src (N i : Nat) (hi : i < N) :
    incident (fullLabels N) (285 + i) = currentStar (srcPrev i) (285 + i) (N - 1 - i) := by
  have h := full_stars_incident N _ (stars_mem N 2 285 i hi)
  have e : (if i = 0 then 2 else 285 + i - 1) = srcPrev i := by unfold srcPrev; split <;> omega
  rw [e] at h; exact h

theorem srcPrev_bounds (i : Nat) : 2 ≤ srcPrev i ∧ srcPrev i < 285 + i := by
  unfold srcPrev; split <;> omega

/-- **Star reindexing.** The scanned curvature of a source is FIB's gradient form, and the
neighbour list `srcNb N i` is a closed star. -/
theorem curv_src_lsum (N i : Nat) (hi : i < N) (lf : Nat → Nat → Nat) (fid : Labels → Nat)
    (g : Nat → Point Rat) (grad : Labels → Gradient)
    (hlf : ∀ f ∈ incident (fullLabels N) (285 + i), ∀ a b, directedEdge a b f = true →
      (a = 285 + i ∨ b = 285 + i) → lf a b = fid f)
    (hg : ∀ f ∈ incident (fullLabels N) (285 + i), g (fid f) = grad f) :
    curvature (fullLabels N) (285 + i) grad =
      some (lsum (srcNb N i) (fun w => det (g (lf w (285 + i))) (g (lf (285 + i) w)) / 2)) ∧
    Cyclic lf (285 + i) (srcNb N i) := by
  have hinc := incident_src N i hi
  obtain ⟨hp2, hpz⟩ := srcPrev_bounds i
  generalize hz : 285 + i = z at hinc hlf hg hpz ⊢
  generalize hp : srcPrev i = p at hinc hp2 hpz ⊢
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have hzp : z ≠ p := by omega
  have hp0 : p ≠ 0 := by omega
  have hp1 : p ≠ 1 := by omega
  unfold srcNb
  rw [hp]
  by_cases hlast : i + 1 < N
  · have hstar : incident (fullLabels N) z = [(p,0,z),(1,p,z),(z,0,z+1),(1,z,z+1)] := by
      rw [hinc]; unfold currentStar; split <;> first | rfl | omega
    have hz' : 286 + i = z + 1 := by omega
    simp only [hlast, ite_true, hz']
    have m1 : (p,0,z) ∈ incident (fullLabels N) z := by rw [hstar]; simp
    have m2 : (1,p,z) ∈ incident (fullLabels N) z := by rw [hstar]; simp
    have m3 : (z,0,z+1) ∈ incident (fullLabels N) z := by rw [hstar]; simp
    have m4 : (1,z,z+1) ∈ incident (fullLabels N) z := by rw [hstar]; simp
    have a1 := hlf _ m1 z p (by simp [directedEdge]) (Or.inl rfl)
    have a2 := hlf _ m1 0 z (by simp [directedEdge]) (Or.inr rfl)
    have a3 := hlf _ m3 z 0 (by simp [directedEdge]) (Or.inl rfl)
    have a4 := hlf _ m3 (z+1) z (by simp [directedEdge]) (Or.inr rfl)
    have a5 := hlf _ m4 z (z+1) (by simp [directedEdge]) (Or.inl rfl)
    have a6 := hlf _ m4 1 z (by simp [directedEdge]) (Or.inr rfl)
    have a7 := hlf _ m2 z 1 (by simp [directedEdge]) (Or.inl rfl)
    have a8 := hlf _ m2 p z (by simp [directedEdge]) (Or.inr rfl)
    refine ⟨?_, ?_⟩
    · rw [interior_curvature (fullLabels N) p z hp2 hpz hstar grad]
      congr 1
      simp only [lsum, a1, a2, a3, a4, a5, a6, a7, a8, hg _ m1, hg _ m2, hg _ m3, hg _ m4,
        det, ConvexUnfolding.SectionC.SourceCurvatureCycle.det2]
      grind
    · intro q hq
      simp only [rot1, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · show lf 0 z = lf z p; rw [a1, a2]
      · show lf (z+1) z = lf z 0; rw [a3, a4]
      · show lf 1 z = lf z (z+1); rw [a5, a6]
      · show lf p z = lf z 1; rw [a7, a8]
  · have hstar : incident (fullLabels N) z = [(p,0,z),(1,p,z),(0,1,z)] := by
      rw [hinc]; unfold currentStar; split <;> first | rfl | omega
    simp only [hlast, ite_false]
    have m1 : (p,0,z) ∈ incident (fullLabels N) z := by rw [hstar]; simp
    have m2 : (1,p,z) ∈ incident (fullLabels N) z := by rw [hstar]; simp
    have m3 : (0,1,z) ∈ incident (fullLabels N) z := by rw [hstar]; simp
    have a1 := hlf _ m1 z p (by simp [directedEdge]) (Or.inl rfl)
    have a2 := hlf _ m1 0 z (by simp [directedEdge]) (Or.inr rfl)
    have a3 := hlf _ m3 z 0 (by simp [directedEdge]) (Or.inl rfl)
    have a4 := hlf _ m3 1 z (by simp [directedEdge]) (Or.inr rfl)
    have a7 := hlf _ m2 z 1 (by simp [directedEdge]) (Or.inl rfl)
    have a8 := hlf _ m2 p z (by simp [directedEdge]) (Or.inr rfl)
    refine ⟨?_, ?_⟩
    · rw [terminal_curvature (fullLabels N) p z hp2 hpz hstar grad]
      congr 1
      simp only [lsum, a1, a2, a3, a4, a7, a8, hg _ m1, hg _ m2, hg _ m3,
        det, ConvexUnfolding.SectionC.SourceCurvatureCycle.det2]
      grind
    · intro q hq
      simp only [rot1, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show lf 0 z = lf z p; rw [a1, a2]
      · show lf 1 z = lf z 0; rw [a3, a4]
      · show lf p z = lf z 1; rw [a7, a8]

/-- Entries of the curvature list are the per-source scans. -/
theorem curvatureList_get (state : ConvexUnfolding.SectionC.KeyedInterpreter.State) (fs : List Labels) :
    ∀ (n next : Nat) (ks : List Rat),
      ConvexUnfolding.SectionD.ActualSourceCurvatures.curvatureList state fs next n = some ks →
      ks.length = n ∧ ∀ i, i < n →
        curvature fs (next + i) (ConvexUnfolding.SectionD.SourceReferenceRows.dictionaryGradient state) =
          some (ks.getD i 0)
  | 0, next, ks, h => by
    simp only [ConvexUnfolding.SectionD.ActualSourceCurvatures.curvatureList, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n+1, next, ks, h => by
    simp only [ConvexUnfolding.SectionD.ActualSourceCurvatures.curvatureList] at h
    cases hc : curvature fs next (ConvexUnfolding.SectionD.SourceReferenceRows.dictionaryGradient state) with
    | none => simp [hc, Option.bind, Bind.bind] at h
    | some k =>
      cases ht : ConvexUnfolding.SectionD.ActualSourceCurvatures.curvatureList state fs (next+1) n with
      | none => simp [hc, ht, Option.bind, Bind.bind] at h
      | some ks' =>
        simp only [hc, ht, Option.bind, Bind.bind, pure, Pure.pure, Option.some.injEq] at h
        subst h
        obtain ⟨hl, hget⟩ := curvatureList_get state fs n (next+1) ks' ht
        refine ⟨by simp [hl], ?_⟩
        intro i hi
        cases i with
        | zero => simpa using hc
        | succ j =>
          have := hget j (by omega)
          rw [show next + (j+1) = next + 1 + j from by omega, this]
          simp

/-- **The geometric curvature of a source is the scanned curvature.** `kap_gradient`'s
hypotheses (the first-order field on the star) are parameters. -/
theorem kap_source (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat)
    (state : ConvexUnfolding.SectionC.KeyedInterpreter.State) (N : Nat) (ks : List Rat)
    (hk : ConvexUnfolding.SectionD.ActualSourceCurvatures.curvatureList state (fullLabels N) 285 N = some ks)
    (i : Nat) (hi : i < N) (fid : Labels → Nat) (g : Nat → Point Rat) (ωk : Nat → Rat)
    (hlf : ∀ f ∈ incident (fullLabels N) (285 + i), ∀ a b, directedEdge a b f = true →
      (a = 285 + i ∨ b = 285 + i) → lf a b = fid f)
    (hg : ∀ f ∈ incident (fullLabels N) (285 + i),
      g (fid f) = ConvexUnfolding.SectionD.SourceReferenceRows.dictionaryGradient state f)
    (hsq : ∀ w ∈ srcNb N i, sq (sub (pos w) (pos (285 + i))) ≠ 0)
    (hdec : ∀ w ∈ srcNb N i, ∀ F, (F = lf (285 + i) w ∨ F = lf w (285 + i)) →
      sub (u F w) (u F (285 + i)) =
        add (smul (dot (g F) (sub (pos w) (pos (285 + i))) / 2) (g F))
          (smul (ωk F) (J (sub (pos w) (pos (285 + i))))))
    (hgc : ∀ w ∈ srcNb N i, dot (g (lf (285 + i) w)) (sub (pos w) (pos (285 + i))) =
      dot (g (lf w (285 + i))) (sub (pos w) (pos (285 + i)))) :
    kap pos u lf (285 + i) (srcNb N i) = ks.getD i 0 := by
  obtain ⟨hc, hcyc⟩ := curv_src_lsum N i hi lf fid g _ hlf hg
  have hkg := kap_gradient pos u lf (285 + i) (srcNb N i) hcyc g ωk hsq hdec hgc
  have hget := (curvatureList_get state (fullLabels N) N 285 ks hk).2 i hi
  rw [hkg]
  exact Option.some.inj (hc.symm.trans hget)

/-! ## 2. Placement of the samples -/

open ConvexUnfolding.SectionC.SourceHeightCompiler ConvexUnfolding.SectionC.SourceTargets
open ConvexUnfolding.SectionC.SourcePlacementInputs ConvexUnfolding.SectionC.SourceConstructor
open ConvexUnfolding.SectionC.SourcePlacement

theorem heightSamples_fst : ∀ (p : Rat × Rat) (rs : List (Rat × Rat)),
    (heightSamples p rs).map Prod.fst = rs.map Prod.fst
  | _, [] => rfl
  | p, r :: rs => by
    simp only [heightSamples, List.map_cons, heightSamples_fst _ rs]; rfl

theorem roundedInputs_fst : ∀ (y : Rat) (bits : Nat) (ts : List Target),
    (roundedInputs y bits ts).map Prod.fst = ts.map (fun r => r.item.y)
  | _, _, [] => rfl
  | y, bits, r :: ts => by
    simp only [roundedInputs, List.map_cons, roundedInputs_fst _ bits ts]; rfl

theorem indexed_y (N T L : Nat) : ∀ (i : Nat) (ws : List Nat),
    (indexedSources N T L i ws).map Weighted.y = (List.range' i ws.length).map (literalSourceY N T L)
  | _, [] => rfl
  | i, w :: ws => by
    simp only [indexedSources, List.map_cons, List.length_cons, List.range'_succ, indexed_y N T L (i+1) ws]

/-- The ordinates of the source samples are the placement `literalSourceY`. -/
theorem sourceHeights_fst (T L : Nat) (weights : List Nat) (bits : Nat) :
    (sourceHeights T L weights bits).map Prod.fst =
      (List.range weights.length).map (literalSourceY weights.length T L) := by
  unfold sourceHeights sourceReliefs
  rw [heightSamples_fst, roundedInputs_fst]
  have h := targets_items ConvexUnfolding.SectionC.SourcePlacementInputs.nu T (weightedSources T L weights)
  have e : (sourceTargets T L weights).map (fun r => r.item.y) =
      ((sourceTargets T L weights).map Target.item).map Weighted.y := by rw [List.map_map]; rfl
  rw [e]; unfold sourceTargets; rw [h]
  unfold weightedSources; rw [indexed_y, List.range_eq_range']

theorem sample_y (T L : Nat) (weights : List Nat) (bits i : Nat) (hi : i < weights.length) :
    ((sourceHeights T L weights bits).getD i (0,0)).1 = literalSourceY weights.length T L i := by
  have h := congrArg (fun l => l[i]?) (sourceHeights_fst T L weights bits)
  simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some] at h
  have hl : i < (sourceHeights T L weights bits).length := by rw [sourceHeights_length]; exact hi
  rw [List.getElem?_eq_getElem hl, Option.map_some, Option.some.injEq] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact h

/-! ## 3. Sums over owned sources -/

/-- Labels `a + i` with `sel[i] = true`. -/
def ownedL : Nat → List Bool → List Nat
  | _, [] => []
  | a, b :: bs => if b then a :: ownedL (a+1) bs else ownedL (a+1) bs

theorem mem_ownedL : ∀ (a : Nat) (sel : List Bool) (z : Nat),
    z ∈ ownedL a sel ↔ a ≤ z ∧ z - a < sel.length ∧ sel.getD (z - a) false = true
  | a, [], z => by simp [ownedL]
  | a, b :: bs, z => by
    have ih := mem_ownedL (a+1) bs z
    cases b with
    | true =>
      simp only [ownedL, ite_true, List.mem_cons, ih, List.length_cons]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · simp
        · refine ⟨by omega, by omega, ?_⟩
          rw [show z - a = (z - (a+1)) + 1 from by omega]; simpa using h3
      · rintro ⟨h1, h2, h3⟩
        by_cases hz : z = a
        · exact Or.inl hz
        · refine Or.inr ⟨by omega, by omega, ?_⟩
          rw [show z - a = (z - (a+1)) + 1 from by omega] at h3; simpa using h3
    | false =>
      simp only [ownedL, Bool.false_eq_true, ite_false, ih, List.length_cons]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, by omega, ?_⟩
        rw [show z - a = (z - (a+1)) + 1 from by omega]; simpa using h3
      · rintro ⟨h1, h2, h3⟩
        by_cases hz : z = a
        · subst hz; simp at h3
        · refine ⟨by omega, by omega, ?_⟩
          rw [show z - a = (z - (a+1)) + 1 from by omega] at h3; simpa using h3

theorem ownedL_nodup : ∀ (a : Nat) (sel : List Bool), (ownedL a sel).Nodup
  | _, [] => List.nodup_nil
  | a, b :: bs => by
    cases b with
    | true =>
      simp only [ownedL, ite_true, List.nodup_cons]
      exact ⟨fun h => by have := (mem_ownedL (a+1) bs a).mp h; omega, ownedL_nodup (a+1) bs⟩
    | false => simpa [ownedL] using ownedL_nodup (a+1) bs

open ConvexUnfolding.SectionI.Fib.Loads (selSum selMoment)

/-- The owned-source sum in closed form. -/
theorem lsum_ownedL (eD ey cy : Rat) : ∀ (a : Nat) (sel : List Bool) (ps : List (Rat × Rat)) (ks : List Rat),
    sel.length ≤ ps.length → sel.length ≤ ks.length →
    lsum (ownedL a sel) (fun z => -(ks.getD (z - a) 0 * (eD + ey * ((ps.getD (z - a) (0,0)).1 - cy)))) =
      -(eD * selSum sel ks) - ey * selMoment cy sel ps ks
  | a, [], ps, ks, _, _ => by
    cases ps <;> cases ks <;> simp [ownedL, lsum, selSum, selMoment] <;> grind
  | a, b :: bs, [], ks, h, _ => by simp at h
  | a, b :: bs, p :: ps, [], _, h => by simp at h
  | a, b :: bs, p :: ps, k :: ks, h1, h2 => by
    have ih := lsum_ownedL eD ey cy (a+1) bs ps ks (by simp at h1; omega) (by simp at h2; omega)
    have hcongr : lsum (ownedL (a+1) bs)
        (fun z => -((k :: ks).getD (z - a) 0 * (eD + ey * (((p :: ps).getD (z - a) (0,0)).1 - cy)))) =
        lsum (ownedL (a+1) bs)
        (fun z => -(ks.getD (z - (a+1)) 0 * (eD + ey * ((ps.getD (z - (a+1)) (0,0)).1 - cy)))) := by
      apply lsum_congr
      intro z hz
      have hz' := ((mem_ownedL (a+1) bs z).mp hz).1
      rw [show z - a = (z - (a+1)) + 1 from by omega]
      simp
    cases b with
    | true =>
      simp only [ownedL, ite_true, lsum_cons, Nat.sub_self, List.getD_cons_zero, hcongr, ih,
        selSum, selMoment]
      grind
    | false =>
      simp only [ownedL, Bool.false_eq_true, ite_false, hcongr, ih, selSum, selMoment]
      grind

theorem lsum_perm {l m : List Nat} (h : l.Perm m) (f : Nat → Rat) : lsum l f = lsum m f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [lsum_cons, ih]
  | swap a b l => simp only [lsum_cons]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Dropping nonpositive terms down to a duplicate-free sublist (as sets). -/
theorem lsum_le_of_sub (l m : List Nat) (hl : l.Nodup) (hm : m.Nodup) (hsub : ∀ z ∈ m, z ∈ l)
    (f : Nat → Rat) (hneg : ∀ z ∈ l, z ∉ m → f z ≤ 0) : lsum l f ≤ lsum m f := by
  have h1 := SS.lsum_filter_le l f (fun z => decide (z ∈ m))
    (fun z hz hP => hneg z hz (by simpa using hP))
  have hp : (l.filter (fun z => decide (z ∈ m))).Perm m := by
    refine (List.perm_ext_iff_of_nodup (hl.filter _) hm).mpr ?_
    intro z; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub z h, h⟩⟩
  rw [← lsum_perm hp f]; exact h1

/-- One term dominates when all the others are nonpositive. -/
theorem lsum_le_one (l : List Nat) (hl : l.Nodup) (b : Nat) (hb : b ∈ l) (f : Nat → Rat)
    (hneg : ∀ z ∈ l, z ≠ b → f z ≤ 0) : lsum l f ≤ f b := by
  have h := lsum_le_of_sub l [b] hl (by simp) (by simpa using hb) f
    (fun z hz hzb => hneg z hz (by simpa using hzb))
  simpa [lsum, Rat.add_zero] using h

/-! ## 4. The source part of the score -/

/-- `O = (1/2, O_y)`, the circumcentre (as `G4.O`). -/
theorem O_eq : G4.O = (1/2, centerY) := rfl

/-- The source term in coordinates: for `p_z = (1/2, y)`, `e·(p_c − p_z) = −(e·(O − p_c) + e_y (y − O_y))`. -/
theorem dot_src (e pc : Point Rat) (y : Rat) :
    dot e (sub pc (1/2, y)) = -(dot e (sub (1/2, centerY) pc) + e.2 * (y - centerY)) := by
  simp only [dot, sub]; grind

/-- **Source part of the score at `X_0`, `X_1`.** -/
theorem source_part (N : Nat) (S : List Nat) (hSn : S.Nodup) (pos : Nat → Point Rat) (kp : Nat → Rat)
    (sel : List Bool) (ps : List (Rat × Rat)) (ks : List Rat) (hsel : sel.length = N)
    (hps : ps.length = N) (hks : ks.length = N) (e pc : Point Rat)
    (heD : 1/32 < dot e (sub G4.O pc)) (hey1 : -1 < e.2) (hey2 : e.2 < 1)
    (hposS : ∀ i, i < N → pos (285 + i) = (1/2, (ps.getD i (0,0)).1))
    (hyc1 : ∀ i, i < N → -(1/1000000) ≤ (ps.getD i (0,0)).1 - centerY)
    (hyc2 : ∀ i, i < N → (ps.getD i (0,0)).1 - centerY ≤ 1/1000000)
    (hkp : ∀ i, i < N → 285 + i ∈ S → kp (285 + i) = ks.getD i 0)
    (hk0 : ∀ i, i < N → 0 ≤ ks.getD i 0)
    (hown : ∀ i, i < N → sel.getD i false = true → 285 + i ∈ S) :
    lsum (S.filter (SS.srcB N)) (fun z => kp z * dot e (sub pc (pos z))) ≤
      -(dot e (sub G4.O pc) * selSum sel ks) - e.2 * selMoment centerY sel ps ks := by
  rw [O_eq] at heD ⊢
  generalize hD : dot e (sub (1/2, centerY) pc) = eD at heD ⊢
  have hterm : ∀ z ∈ S.filter (SS.srcB N), kp z * dot e (sub pc (pos z)) =
      -(ks.getD (z - 285) 0 * (eD + e.2 * ((ps.getD (z - 285) (0,0)).1 - centerY))) := by
    intro z hz
    obtain ⟨hzS, hzb⟩ := List.mem_filter.mp hz
    simp only [SS.srcB, Bool.and_eq_true, decide_eq_true_eq] at hzb
    have hz' : 285 + (z - 285) = z := by omega
    have h1 := hkp (z - 285) (by omega) (by rw [hz']; exact hzS)
    have h2 := hposS (z - 285) (by omega)
    rw [hz'] at h1 h2
    rw [h1, h2, dot_src, hD]; grind
  have hsub : ∀ z ∈ ownedL 285 sel, z ∈ S.filter (SS.srcB N) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := (mem_ownedL 285 sel z).mp hz
    have hz' : 285 + (z - 285) = z := by omega
    have := hown (z - 285) (by omega) h3
    rw [hz'] at this
    exact List.mem_filter.mpr ⟨this, by simp [SS.srcB]; omega⟩
  have hle := lsum_le_of_sub (S.filter (SS.srcB N)) (ownedL 285 sel) (hSn.filter _) (ownedL_nodup _ _) hsub
    (fun z => kp z * dot e (sub pc (pos z))) (by
      intro z hz _
      rw [hterm z hz]
      obtain ⟨_, hzb⟩ := List.mem_filter.mp hz
      simp only [SS.srcB, Bool.and_eq_true, decide_eq_true_eq] at hzb
      have hk := hk0 (z - 285) (by omega)
      have ha := hyc1 (z - 285) (by omega)
      have hb := hyc2 (z - 285) (by omega)
      generalize (ps.getD (z - 285) (0,0)).1 - centerY = d at ha hb
      generalize ks.getD (z - 285) 0 = k at hk
      have m1 := Rat.mul_nonneg (show 0 ≤ 1 + e.2 by grind) (show 0 ≤ 1/1000000 + d by grind)
      have m2 := Rat.mul_nonneg (show 0 ≤ 1 - e.2 by grind) (show 0 ≤ 1/1000000 - d by grind)
      have hpos : 0 ≤ eD + e.2 * d := by grind
      have := Rat.mul_nonneg hk hpos
      grind)
  have hcong : lsum (ownedL 285 sel) (fun z => kp z * dot e (sub pc (pos z))) =
      lsum (ownedL 285 sel) (fun z => -(ks.getD (z - 285) 0 * (eD + e.2 * ((ps.getD (z - 285) (0,0)).1 - centerY)))) :=
    lsum_congr _ _ _ (fun z hz => hterm z (hsub z hz))
  rw [hcong, lsum_ownedL eD e.2 centerY 285 sel ps ks (by omega) (by omega)] at hle
  exact hle

/-- **Source part of the score at `X_2`.** One owned source in `S` suffices. -/
theorem source_part2 (N : Nat) (S : List Nat) (hSn : S.Nodup) (pos : Nat → Point Rat) (kp : Nat → Rat)
    (ps : List (Rat × Rat)) (ks : List Rat) (e : Point Rat) (Y : Rat) (hY : centerY < Y)
    (heD : 0 < dot e (sub G4.O (1/2, Y)))
    (hposS : ∀ i, i < N → pos (285 + i) = (1/2, (ps.getD i (0,0)).1))
    (hyc : ∀ i, i < N → (ps.getD i (0,0)).1 ≤ centerY)
    (hkp : ∀ i, i < N → 285 + i ∈ S → kp (285 + i) = ks.getD i 0)
    (hk0 : ∀ i, i < N → 0 ≤ ks.getD i 0) (i0 : Nat) (hi0 : i0 < N) (hin : 285 + i0 ∈ S) :
    lsum (S.filter (SS.srcB N)) (fun z => kp z * dot e (sub (1/2, Y) (pos z))) ≤
      -(ks.getD i0 0 * dot e (sub G4.O (1/2, Y))) := by
  rw [O_eq] at heD ⊢
  generalize hD : dot e (sub (1/2, centerY) (1/2, Y)) = eD at heD ⊢
  have hey : e.2 * (centerY - Y) = eD := by rw [← hD]; simp only [dot, sub]; grind
  -- every source term is `≤ −κ·eD`
  have hterm : ∀ i, i < N → 285 + i ∈ S → kp (285 + i) * dot e (sub (1/2, Y) (pos (285 + i))) ≤
      -(ks.getD i 0 * eD) := by
    intro i hi hS
    rw [hkp i hi hS, hposS i hi, dot_src, hD]
    have hk := hk0 i hi
    have hy := hyc i hi
    generalize (ps.getD i (0,0)).1 = y at hy
    generalize ks.getD i 0 = k at hk
    -- `e_y < 0` and `y ≤ O_y`, so `e_y (y − O_y) ≥ 0`
    have hneg : e.2 < 0 := by
      by_cases h : e.2 < 0
      · exact h
      · have := Rat.mul_nonneg (show 0 ≤ e.2 by grind) (show 0 ≤ Y - centerY by grind); grind
    have h1 := Rat.mul_nonneg (show 0 ≤ -e.2 by grind) (show 0 ≤ centerY - y by grind)
    have h2 := Rat.mul_nonneg hk (show 0 ≤ e.2 * (y - centerY) by grind)
    grind
  have hb : 285 + i0 ∈ S.filter (SS.srcB N) := List.mem_filter.mpr ⟨hin, by simp [SS.srcB]; omega⟩
  have hle := lsum_le_one (S.filter (SS.srcB N)) (hSn.filter _) (285 + i0) hb
    (fun z => kp z * dot e (sub (1/2, Y) (pos z))) (by
      intro z hz _
      obtain ⟨hzS, hzb⟩ := List.mem_filter.mp hz
      simp only [SS.srcB, Bool.and_eq_true, decide_eq_true_eq] at hzb
      have hz' : 285 + (z - 285) = z := by omega
      have h := hterm (z - 285) (by omega) (by rw [hz']; exact hzS)
      rw [hz'] at h
      have := Rat.mul_nonneg (hk0 (z - 285) (by omega)) (Rat.le_of_lt heD)
      grind)
  have h0 := hterm i0 hi0 hin
  grind

end ConvexUnfolding.SectionI.Fib.SSrc
