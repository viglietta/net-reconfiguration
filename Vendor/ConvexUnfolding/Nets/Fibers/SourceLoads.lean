module

public import ConvexUnfolding.Polyhedron.Source.ActualSourceCurvatures
public import ConvexUnfolding.Formula.SATWeights
public import ConvexUnfolding.Nets.Fibers.H2Scores

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The owner-load form of the constructor assertion (4.1) for the Lean reference

AMB Lemma 4.4 uses the constructor's run-time assertion (4.1)
`Σ_i |κ_i − ν w_i/T| < 2ν 2^-L/(10^6 T)` in its owner-load form: for the sources owned by a root
with load `W`, `Σ κ_i` is within that tolerance of `νW/T`. The Lean reference (source compiler) has no such assertion; it has the inherited bound
`SourceMassBounds.source_mass_error`: `Σ_i |κ_i − mass_i| < massBudget T L = ν/(10^6 T 2^L)`
with `mass_i = ν w_i/T`. This module proves:

* `selSum_gap`: for every selector, the selected curvature sum differs from the selected mass
  sum by at most `massError` (any target list);
* `owner_load_mass`: for the actual source curvature list of the Lean reference at **every**
  compression `L` and every selector `sel` (an owner class),
  `−massBudget T L < Σ_sel κ_i − ν·choose(weights, sel)/T < massBudget T L` — the owner-load
  form of (4.1), with the stronger constant `1` instead of `2`;
* `owner_load_mass_scanned`: the same for the curvature list read off the actual labelled mesh
  (`ActualSourceCurvatures.curvatureList`), via `actual_source_curvatures`;
* `load_lower`: if the owner class has load `≥ τT + 1` then `Σ_sel κ_i > ντ + w − w/10^6`,
  `w = ν/T` — the hypothesis `hS` of `Scores.lemma44_root` (which allows `2w/10^6`);
* `selMoment_le`: the moment term `−e_y Σ_sel κ_i (y_i − c)` is at most the inherited weighted
  moment when `|e_y| ≤ 1` and the curvatures are nonnegative; with
  `actual_scanned_curvature_moment` it is `< momentBudget T L ≤ 4δw/10^6` (`moment_term_bound`),
  the hypothesis `hM` of `Scores.lemma44_root`;
* `lemma44_root_lean`: `Scores.lemma44_root` with `hS` and `hM` discharged from the Lean
  reference, for every `L`; the remaining inputs are the footprint scalar `eD > 1/32`, the
  bound `|e_y| ≤ 1` and the score decomposition (geometry: Lemma 4.3 and H2.1).

All statements hold for every `L`, hence for `L = compressionBits H̄`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.Loads

open ConvexUnfolding.SectionC
open HistoryPlan KeyedInterpreter SourceReferenceGradients SourceFanGeometry
  SourceCurvatureCycle SourceConstructor SourceFinitePrecision SourcePlacement SourcePlacementInputs
  CircuitProgram FixedAssociation SourceMassBounds SourceMomentBounds SourceCurvatureMargin
  SourceTargets SourceTargetBounds SourcePrecisionBudget CircuitBounds DyadicBounds
open ConvexUnfolding.SectionD
open ConvexUnfolding.SectionD.SourceOverlay ConvexUnfolding.SectionD.SourceReferenceSplice

/-- Selected sum `Σ_{sel_i} k_i` (the shorter list decides the length). -/
def selSum : List Bool → List Rat → Rat
  | b :: bs, k :: ks => (if b then k else 0) + selSum bs ks
  | _, _ => 0

theorem massError_nonneg (nu : Rat) (T : Nat) : ∀ (y : Rat) (bits : Nat) (rs : List Target),
    0 ≤ massError nu T y bits rs
  | _, _, [] => by change (0:Rat) ≤ 0; decide
  | y, bits, r :: rs => by
    change 0 ≤ (current y bits r rs - mass nu T r.item).abs + massError nu T r.item.y bits rs
    have h1 := @Rat.abs_nonneg (current y bits r rs - mass nu T r.item)
    have h2 := massError_nonneg nu T r.item.y bits rs
    grind

/-- Selected curvatures versus selected masses, for any target list. -/
theorem selSum_gap (nu : Rat) (T : Nat) : ∀ (y : Rat) (bits : Nat) (rs : List Target) (sel : List Bool),
    Bounded (selSum sel (compiledCurvatures y bits rs) - selSum sel (rs.map (fun r => mass nu T r.item)))
      (massError nu T y bits rs)
  | _, _, [], sel => by
    cases sel <;> (change Bounded (0-0) 0; unfold Bounded; grind)
  | y, bits, r :: rs, [] => by
    change Bounded (0-0) (massError nu T y bits (r :: rs))
    have := massError_nonneg nu T y bits (r :: rs)
    unfold Bounded; grind
  | y, bits, r :: rs, b :: bs => by
    have ih := selSum_gap nu T r.item.y bits rs bs
    change Bounded ((if b then current y bits r rs else 0) + selSum bs (compiledCurvatures r.item.y bits rs) -
        ((if b then mass nu T r.item else 0) + selSum bs (rs.map (fun r => mass nu T r.item))))
      ((current y bits r rs - mass nu T r.item).abs + massError nu T r.item.y bits rs)
    cases b with
    | true =>
      have h := bounded_add _ _ _ _ (abs_bounded (current y bits r rs - mass nu T r.item)) ih
      simp only [↓reduceIte]
      have e : current y bits r rs + selSum bs (compiledCurvatures r.item.y bits rs) -
          (mass nu T r.item + selSum bs (rs.map (fun r => mass nu T r.item))) =
          (current y bits r rs - mass nu T r.item) +
          (selSum bs (compiledCurvatures r.item.y bits rs) - selSum bs (rs.map (fun r => mass nu T r.item))) := by
        grind
      rw [e]; exact h
    | false =>
      have h0 := @Rat.abs_nonneg (current y bits r rs - mass nu T r.item)
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold Bounded at ih ⊢
      grind

/-- Selected masses of a weight list. -/
theorem selSum_masses (nu : Rat) (T : Nat) : ∀ (ws : List Nat) (sel : List Bool),
    selSum sel (ws.map (fun w : Nat => nu*((w:Rat)/(T:Rat)))) = nu*(((SATWeights.choose ws sel : Nat) : Rat)/(T:Rat))
  | [], sel => by cases sel <;> (simp only [List.map_nil, selSum, SATWeights.choose]; grind)
  | w :: ws, [] => by simp only [selSum, SATWeights.choose]; grind
  | w :: ws, b :: bs => by
    have ih := selSum_masses nu T ws bs
    simp only [List.map_cons, selSum, SATWeights.choose]
    rw [ih]
    cases b <;> simp only [Bool.toNat_true, Bool.toNat_false, ↓reduceIte, Bool.false_eq_true] <;>
      push_cast <;> grind

theorem indexed_masses (nu : Rat) (N T L : Nat) : ∀ (i : Nat) (ws : List Nat),
    (indexedSources N T L i ws).map (fun r => mass nu T r) = ws.map (fun w : Nat => nu*((w:Rat)/(T:Rat)))
  | _, [] => rfl
  | i, w :: ws => by
    simp only [indexedSources, List.map_cons]
    rw [indexed_masses nu N T L (i+1) ws]
    rfl

theorem source_masses (T L : Nat) (weights : List Nat) :
    (sourceTargets T L weights).map (fun r => mass nu T r.item) =
      weights.map (fun w : Nat => nu*((w:Rat)/(T:Rat))) := by
  have h := targets_items nu T (weightedSources T L weights)
  have e : (sourceTargets T L weights).map (fun r => mass nu T r.item) =
      ((targets nu T (weightedSources T L weights)).map Target.item).map (fun r => mass nu T r) := by
    rw [List.map_map]; rfl
  rw [e, h]
  exact indexed_masses nu weights.length T L 0 weights

/-- **Owner-load form of (4.1) for the Lean reference, every compression `L`.** -/
theorem owner_load_mass (T L : Nat) (weights : List Nat) (hN : 0 < weights.length) (hT : 0 < T)
    (hs : weights.sum = 3*T) (sel : List Bool) :
    -(massBudget T L) <
      selSum sel (compiledCurvatures rootY (initialBits T weights.length L) (sourceTargets T L weights)) -
        nu*(((SATWeights.choose weights sel : Nat) : Rat)/(T:Rat)) ∧
    selSum sel (compiledCurvatures rootY (initialBits T weights.length L) (sourceTargets T L weights)) -
        nu*(((SATWeights.choose weights sel : Nat) : Rat)/(T:Rat)) < massBudget T L := by
  have hg := selSum_gap nu T rootY (initialBits T weights.length L) (sourceTargets T L weights) sel
  rw [source_masses, selSum_masses] at hg
  have he := source_mass_error T L weights hN hT hs
  unfold Bounded at hg
  constructor <;> grind

/-- The same for the curvature list scanned from the actual labelled mesh. -/
theorem owner_load_mass_scanned (env : List Node)
    (hrun : run [] MacroCircuitData.program = some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief) = some last)
    (hN : 0 < weights.length) (hT : 0 < T) (hw : ∀ w, w ∈ weights → 0 < w)
    (hs : weights.sum = 3*T) (ks : List Rat)
    (hk : ActualSourceCurvatures.curvatureList
      (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length = some ks)
    (sel : List Bool) :
    -(massBudget T L) < selSum sel ks - nu*(((SATWeights.choose weights sel : Nat) : Rat)/(T:Rat)) ∧
    selSum sel ks - nu*(((SATWeights.choose weights sel : Nat) : Rat)/(T:Rat)) < massBudget T L := by
  have he := ActualSourceCurvatures.actual_source_curvatures env hrun T L weights relief last hkey hN hT hw hs
  have hks := Option.some.inj (hk.symm.trans he)
  rw [hks]
  exact owner_load_mass T L weights hN hT hs sel

/-- `massBudget T L ≤ (ν/T)/10^6` for every `L`. -/
theorem massBudget_le (T L : Nat) (hT : 0 < T) : massBudget T L ≤ (nu/(T:Rat))/1000000 := by
  have ht : 0 < (T:Rat) := Rat.natCast_pos.mpr hT
  have hp : 1 ≤ (2:Rat)^L := power_one_le L
  have hle : 1000000*(T:Rat) ≤ 1000000*(T:Rat)*(2:Rat)^L := by
    have := Rat.mul_le_mul_of_nonneg_left hp (show (0:Rat) ≤ 1000000*(T:Rat) by grind)
    grind
  have hi := (positive_inverse_bound _ _ (show 0 < 1000000*(T:Rat) by grind) hle).2
  have hm := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt nu_positive)
  have e1 : massBudget T L = nu*(1/(1000000*(T:Rat)*(2:Rat)^L)) := by
    unfold massBudget; simp only [Rat.div_def, Rat.one_mul]
  have e2 : (nu/(T:Rat))/1000000 = nu*(1/(1000000*(T:Rat))) := by
    simp only [Rat.div_def, Rat.one_mul, Rat.inv_mul_rev]; grind
  rw [e1, e2]; exact hm

/-- A load `≥ τT + 1` forces `Σ_sel κ > ντ + w − w/10^6` (`w = ν/T`), every `L`. -/
theorem load_lower (T L : Nat) (weights : List Nat) (hN : 0 < weights.length) (hT : 0 < T)
    (hs : weights.sum = 3*T) (sel : List Bool) (τ : Nat)
    (hload : τ*T + 1 ≤ SATWeights.choose weights sel) :
    nu*(τ:Rat) + nu/(T:Rat) - (nu/(T:Rat))/1000000 <
      selSum sel (compiledCurvatures rootY (initialBits T weights.length L) (sourceTargets T L weights)) := by
  have ht : 0 < (T:Rat) := Rat.natCast_pos.mpr hT
  obtain ⟨h1, _⟩ := owner_load_mass T L weights hN hT hs sel
  have hb := massBudget_le T L hT
  have hc : ((τ*T + 1 : Nat) : Rat) ≤ ((SATWeights.choose weights sel : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr hload
  push_cast at hc
  have hw : 0 ≤ nu/(T:Rat) := Rat.le_of_lt (Scores.div_pos' nu_positive ht)
  have hm := Rat.mul_le_mul_of_nonneg_left hc hw
  have e1 : nu*(((SATWeights.choose weights sel : Nat) : Rat)/(T:Rat)) =
      nu/(T:Rat) * ((SATWeights.choose weights sel : Nat) : Rat) := by grind
  have e2 : nu/(T:Rat) * ((τ:Rat)*(T:Rat) + 1) = nu*(τ:Rat) + nu/(T:Rat) := by grind
  grind

/-! ## The moment term -/

/-- Selected first moment `Σ_sel k_i (y_i − c)` over samples `(y_i, h_i)`. -/
def selMoment (c : Rat) : List Bool → List Sample → List Rat → Rat
  | b :: bs, p :: ps, k :: ks => (if b then k*(p.1 - c) else 0) + selMoment c bs ps ks
  | _, _, _ => 0

theorem abs_ge_neg (x : Rat) : -x ≤ x.abs ∧ x ≤ x.abs := by
  have := abs_bounded x; unfold Bounded at this; grind

theorem weightedMoment_nonneg (c : Rat) : ∀ (ps : List Sample) (ks : List Rat), (∀ k, k ∈ ks → 0 ≤ k) →
    0 ≤ ActualSourceCurvatures.weightedMoment c ps ks
  | [], ks, _ => by cases ks <;> (simp only [ActualSourceCurvatures.weightedMoment]; decide)
  | p :: ps, [], _ => by simp only [ActualSourceCurvatures.weightedMoment]; decide
  | p :: ps, k :: ks, hk => by
    have ih := weightedMoment_nonneg c ps ks (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    have := Rat.mul_nonneg (hk k (by simp)) (@Rat.abs_nonneg (p.1 - c))
    simp only [ActualSourceCurvatures.weightedMoment]
    grind

/-- `−e_y · Σ_sel κ_i (y_i − c) ≤ Σ_i κ_i |y_i − c|` when `|e_y| ≤ 1` and all `κ_i ≥ 0`. -/
theorem selMoment_le (c ey : Rat) (h1 : ey ≤ 1) (h2 : -1 ≤ ey) :
    ∀ (sel : List Bool) (ps : List Sample) (ks : List Rat), (∀ k, k ∈ ks → 0 ≤ k) →
      -(ey * selMoment c sel ps ks) ≤ ActualSourceCurvatures.weightedMoment c ps ks
  | [], ps, ks, hk => by
    have := weightedMoment_nonneg c ps ks hk
    simp only [selMoment]; grind
  | b :: bs, [], ks, hk => by
    have := weightedMoment_nonneg c [] ks hk
    simp only [selMoment]; grind
  | b :: bs, p :: ps, [], _ => by simp only [selMoment, ActualSourceCurvatures.weightedMoment]; grind
  | b :: bs, p :: ps, k :: ks, hk => by
    have ih := selMoment_le c ey h1 h2 bs ps ks (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    have hk0 : 0 ≤ k := hk k (by simp)
    simp only [selMoment, ActualSourceCurvatures.weightedMoment]
    have hwm0 : 0 ≤ k*(p.1-c).abs := Rat.mul_nonneg hk0 Rat.abs_nonneg
    obtain ⟨a1, a2⟩ := abs_ge_neg (p.1 - c)
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; grind
    | true =>
      simp only [↓reduceIte]
      -- -(ey*k*(y-c)) ≤ k*|y-c|
      have t1 : -(ey*(p.1-c)) ≤ (p.1-c).abs := by
        by_cases hs : 0 ≤ p.1 - c
        · have := Rat.mul_le_mul_of_nonneg_right h2 hs; grind
        · have := Rat.mul_le_mul_of_nonneg_right h1 (show 0 ≤ -(p.1-c) by grind); grind
      have t2 := Rat.mul_le_mul_of_nonneg_left t1 hk0
      have e : -(ey * (k*(p.1-c) + selMoment c bs ps ks)) =
          k*(-(ey*(p.1-c))) + -(ey*selMoment c bs ps ks) := by grind
      rw [e]; grind

/-- `momentBudget T L ≤ 4δ(ν/T)/10^6`, every `L`. -/
theorem momentBudget_le (T L : Nat) (hT : 0 < T) :
    momentBudget T L ≤ 4*delta*(nu/(T:Rat))/1000000 := by
  have hb := massBudget_le T L hT
  have e1 : momentBudget T L = 4*delta*massBudget T L := by
    unfold momentBudget massBudget; simp only [Rat.div_def]; grind
  have hd : 0 ≤ 4*delta := by unfold delta; decide +kernel
  have := Rat.mul_le_mul_of_nonneg_left hb hd
  rw [e1]; grind

/-- The moment term of Lemma 4.4 for the actual scanned curvatures, every `L`. -/
theorem moment_term_bound (env : List Node)
    (hrun : run [] MacroCircuitData.program = some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief) = some last)
    (hN : 0 < weights.length) (hT : 0 < T) (hw : ∀ w, w ∈ weights → 0 < w)
    (hs : weights.sum = 3*T) (ks : List Rat)
    (hk : ActualSourceCurvatures.curvatureList
      (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length = some ks)
    (sel : List Bool) (ey : Rat) (h1 : ey ≤ 1) (h2 : -1 ≤ ey) :
    -(ey * selMoment centerY sel (sourceHeights T L weights (initialBits T weights.length L)) ks) <
      4*delta*(nu/(T:Rat))/1000000 := by
  obtain ⟨hpos, _⟩ := ActualSourceCurvatures.actual_scanned_curvature_margin env hrun T L weights relief
    last hkey hN hT hw hs ks hk
  have hhalf : 0 < halfMass T := by
    unfold halfMass
    exact Scores.div_pos' nu_positive (by have := Rat.natCast_pos.mpr hT; grind)
  have hk0 : ∀ k, k ∈ ks → 0 ≤ k := fun k hk' => Rat.le_of_lt (by have := hpos k hk'; grind)
  have hm := selMoment_le centerY ey h1 h2 sel (sourceHeights T L weights (initialBits T weights.length L)) ks hk0
  obtain ⟨_, hlt⟩ := ActualSourceCurvatures.actual_scanned_curvature_moment env hrun T L weights relief
    last hkey hN hT hw hs ks hk
  have hb := momentBudget_le T L hT
  grind

/-- `Scores.nu` and the constructor's `nu` coincide. -/
theorem nu_eq : Scores.nu = nu := rfl
/-- `Scores.delta` and the constructor's `delta` coincide. -/
theorem delta_eq : Scores.delta = delta := rfl

/-- **AMB Lemma 4.4 (roots `X_0`, `X_1`) for the Lean reference, every `L`.** If the owner class
`sel` of the root has load `≥ τT+1`, the score `q` satisfies the decomposition
`q ≤ (ντ + η − Σ_sel κ)·eD − e_y·Σ_sel κ_i(y_i − O_y)` (baseline term `≤ (ντ+η)eD`, helpers
`≤ 0`: Lemma 4.3 and Cor. 6.3(b)), `eD > 1/32` and `|e_y| ≤ 1` (footprint constants G4),
then `q < −ν/(64T)`. -/
theorem lemma44_root_lean (env : List Node)
    (hrun : run [] MacroCircuitData.program = some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief) = some last)
    (hN : 0 < weights.length) (hT : 0 < T) (hw : ∀ w, w ∈ weights → 0 < w)
    (hs : weights.sum = 3*T) (ks : List Rat)
    (hk : ActualSourceCurvatures.curvatureList
      (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length = some ks)
    (sel : List Bool) (τ : Nat) (hload : τ*T + 1 ≤ SATWeights.choose weights sel)
    (eD ey q : Rat) (heD : 1/32 < eD) (h1 : ey ≤ 1) (h2 : -1 ≤ ey)
    (hq : q ≤ (nu*(τ:Rat) + (nu/(T:Rat))/64 - selSum sel ks)*eD -
      ey * selMoment centerY sel (sourceHeights T L weights (initialBits T weights.length L)) ks) :
    q < -((nu/(T:Rat))/64) := by
  have ht : 0 < (T:Rat) := Rat.natCast_pos.mpr hT
  have he := ActualSourceCurvatures.actual_source_curvatures env hrun T L weights relief last hkey hN hT hw hs
  have hks := Option.some.inj (hk.symm.trans he)
  have hS := load_lower T L weights hN hT hs sel τ hload
  rw [← hks] at hS
  have hM := moment_term_bound env hrun T L weights relief last hkey hN hT hw hs ks hk sel ey h1 h2
  have hw0 : 0 < nu/(T:Rat) := Scores.div_pos' nu_positive ht
  refine Scores.lemma44_root (nu/(T:Rat)) (nu*(τ:Rat)) (selSum sel ks) eD
    (-(ey * selMoment centerY sel (sourceHeights T L weights (initialBits T weights.length L)) ks)) q hw0
    ?_ heD ?_ ?_
  · grind
  · rw [delta_eq]; exact Rat.le_of_lt hM
  · grind

end ConvexUnfolding.SectionI.Fib.Loads
