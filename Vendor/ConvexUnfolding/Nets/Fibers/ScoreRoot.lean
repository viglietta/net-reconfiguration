module

public import ConvexUnfolding.Nets.Fibers.ScoreBase

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The score at a root: `q(X_c) < −ν/(64T)` (AMB Lemma 4.4) from the Lean reference

Proved, for every input, every compression `L` and every `H`:

* `src_y_bounds`: the placement `y_i = literalSourceY N T L i` satisfies
  `−10^-6 ≤ y_i − O_y ≤ 0` (`i ≤ N`);
* `hqx_root01` (roots `X_0`, `X_1`): let `S` be a duplicate-free descendant list of `X_c` of the
  Lemma 4.3 shape (`HU.desc_mask_dec`), `y ∈ G4.candidates c`, positions the reference footprint on
  fixed labels and `(1/2, y_i)` on sources, the owner class `sel` of load `≥ τ_c T + 1` contained in
  `S`, the geometric curvatures at the sources in `S` equal to the scanned `ks`, the baseline curvature
  `κ_{C_c} = R²/factor_c` with `R² ≤ factor_c·desired_c` (e.g. `R = baselineRelief c T`), and the
  helpers of `S` of nonnegative curvature. Then `q(X_c) = qS … (p_y − p_c) p_c < −ν/(64T)`;
* `hqx_root2` (root `X_2`): the same with one source `285 + i₀ ∈ S` (any owner) and `τ_2 = 0`.

So the hypothesis `hqx` of `RM.root_reject_mask` (with `μ = ν/(64T)`) is reduced to: the curvature
identifications at sources (`SSrc.kap_source`: TT's first-order field on the source stars) and at
`C_c` (`SBase.base_curv`: the stellar gradient form), the source positions in the layout, owned
sources being descendants (`hown`), and the helper signs `κ_z ≥ 0` (`hhelp`; item 3, open).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.SRoot

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionC
open HistoryPlan KeyedInterpreter SourceReferenceGradients SourceFanGeometry
  SourceCurvatureCycle SourceConstructor SourceFinitePrecision SourcePlacement SourcePlacementInputs
  CircuitProgram FixedAssociation SourceMassBounds SourceMomentBounds SourceCurvatureMargin
  SourceTargets SourceTargetBounds SourcePrecisionBudget CircuitBounds DyadicBounds
open ConvexUnfolding.SectionD ConvexUnfolding.SectionD.SourceOverlay ConvexUnfolding.SectionD.SourceReferenceSplice
open ConvexUnfolding.SectionI.Fib.Loads (selSum selMoment)

theorem src_y_bounds (N T L i : Nat) (hN : 0 < N) (hT : 0 < T) (hi : i ≤ N) :
    -(1/1000000) ≤ literalSourceY N T L i - centerY ∧ literalSourceY N T L i ≤ centerY := by
  have he1 := Place.epsilon_le T L hT
  have he0 := Place.epsilon_nonneg T L hT
  have hr1 := Place.ratio_le_one i N hN hi
  have hr0 : 0 ≤ (i:Rat)/(N:Rat) := by
    rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hN)))
  obtain ⟨hc0, hc1⟩ := fixed_center_bounds
  have hcr : rootY < 1 := by unfold rootY delta; decide +kernel
  unfold literalSourceY
  generalize (i:Rat)/(N:Rat) = r at hr0 hr1 ⊢
  have ha0 : 0 ≤ epsilon T L * r := Rat.mul_nonneg he0 hr0
  have ha1 : epsilon T L * r ≤ 1/1000000 := by
    have := Rat.mul_le_mul_of_nonneg_left hr1 he0; grind
  generalize epsilon T L * r = a at ha0 ha1 ⊢
  have h1 := Rat.mul_le_mul_of_nonneg_left (show centerY ≤ 1 by grind) ha0
  have h2 := Rat.mul_nonneg ha0 (Rat.le_of_lt hc0)
  constructor <;> grind

theorem nu_RS : ConvexUnfolding.SectionI.ReliefSelection.nu = nu := by
  unfold ConvexUnfolding.SectionI.ReliefSelection.nu nu DyadicBounds.power; rfl

theorem eta_eq (T : Nat) : ConvexUnfolding.SectionI.ReliefSelection.eta T = (nu/(T:Rat))/64 := by
  unfold ConvexUnfolding.SectionI.ReliefSelection.eta
  rw [nu_RS]; simp only [Rat.div_def, Rat.inv_mul_rev]; grind

theorem pt2 : G4.pt 2 = (1/2, rootY) := by decide +kernel

theorem dotG (a b : Point Rat) : G4.dot a b = dot a b := rfl
theorem subG (a b : Point Rat) : G4.sub a b = sub a b := rfl

theorem base_lt (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) : L43.baseOf c < 285 ∧ SS.srcB 0 (L43.baseOf c) = false := by
  obtain ⟨_, hb⟩ := HU.rows_of c hc
  unfold L43.baseOf SS.srcB
  rcases hb with h | h | h <;> rw [h] <;> simp

/-- **`q(X_c) < −ν/(64T)` for `c ∈ {0, 1}`** (AMB Lemma 4.4 for the Lean reference). -/
theorem hqx_root01 (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output) (href : Con.reference H x = some o)
    (env : List Node) (hrun : run [] MacroCircuitData.program = some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief) = some last)
    (hN : 0 < weights.length) (hT : 0 < T) (hw : ∀ w, w ∈ weights → 0 < w)
    (hs : weights.sum = 3*T) (ks : List Rat)
    (hk : ActualSourceCurvatures.curvatureList
      (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length = some ks)
    (c : Nat) (hc : c = 0 ∨ c = 1)
    (sel : List Bool) (hsel : sel.length = weights.length)
    (hload : (ConvexUnfolding.SectionI.ReliefSelection.baselineLoad c)*T + 1 ≤ SATWeights.choose weights sel)
    (y : Nat) (hcand : y ∈ G4.candidates c) (S : List Nat) (hSn : S.Nodup)
    (hshape : ∀ z ∈ S, z = c ∨ MC.Src weights.length z ∨ z = L43.baseOf c ∨ G4.isHelper (G4.guardOf c) z = true)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat) (nb : Nat → List Nat)
    (hpos : ∀ v, v < 285 → pos v = Ext.refP o v)
    (hposS : ∀ i, i < weights.length → pos (285 + i) = (1/2, literalSourceY weights.length T L i))
    (hhelp : ∀ z ∈ S, G4.isHelper (G4.guardOf c) z = true → 0 ≤ kap pos u lf z (nb z))
    (hkp : ∀ i, i < weights.length → 285 + i ∈ S → kap pos u lf (285 + i) (nb (285 + i)) = ks.getD i 0)
    (hown : ∀ i, i < weights.length → sel.getD i false = true → 285 + i ∈ S)
    (R : Rat) (hR : R * R ≤ ConvexUnfolding.SectionI.ReliefSelection.baselineFactor c *
      ConvexUnfolding.SectionI.ReliefSelection.desired c T)
    (hkC : L43.baseOf c ∈ S → kap pos u lf (L43.baseOf c) (nb (L43.baseOf c)) =
      R * R / ConvexUnfolding.SectionI.ReliefSelection.baselineFactor c) :
    qS pos u lf nb S (sub (pos y) (pos c)) (pos c) < -((nu/(T:Rat))/64) := by
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  have hpt : ∀ v, v < 285 → pos v = G4.pt v := fun v hv => (hpos v hv).trans (RG4.refP_pt H x src hx o href v hv)
  have hyl : y < 285 := RG4.helper_lt c hc3 y (List.mem_filter.mp (by unfold G4.candidates at hcand; exact hcand)).2
  have hcl : c < 285 := by omega
  obtain ⟨hg1, _, hg3, hg4⟩ := G4.g4_spec c hc3 y hcand
  simp only [dotG, subG] at hg1 hg3 hg4
  have hmu : G4.mu c = 1/32 := by
    unfold G4.mu; split
    · exfalso; omega
    · rfl
  rw [hmu] at hg1
  rw [← hpt y hyl, ← hpt c hcl] at hg1 hg3 hg4
  generalize he : sub (pos y) (pos c) = e at hg1 hg3 hg4 ⊢
  generalize hD : dot e (sub G4.O (pos c)) = eD at hg1
  have heD0 : 0 < eD := by grind
  -- the baseline bound `B`
  have hBnn : 0 ≤ ConvexUnfolding.SectionI.ReliefSelection.nu *
      (ConvexUnfolding.SectionI.ReliefSelection.baselineLoad c : Rat) + ConvexUnfolding.SectionI.ReliefSelection.eta T := by
    rw [nu_RS, eta_eq]
    have hn : 0 < nu := by unfold nu; decide +kernel
    have hw0 : 0 < nu/(T:Rat) := Scores.div_pos' hn (Rat.natCast_pos.mpr hT)
    have := Rat.mul_nonneg (Rat.le_of_lt hn) (Rat.natCast_nonneg : (0:Rat) ≤ (ConvexUnfolding.SectionI.ReliefSelection.baselineLoad c : Rat))
    grind
  have hss := SS.score_split H x src hx o href weights.length c y hc3 S hSn hshape hcand pos u lf nb hpos hhelp
    ((ConvexUnfolding.SectionI.ReliefSelection.nu * (ConvexUnfolding.SectionI.ReliefSelection.baselineLoad c : Rat) +
      ConvexUnfolding.SectionI.ReliefSelection.eta T) * eD)
    (Rat.mul_nonneg hBnn (Rat.le_of_lt heD0)) (by
      intro hb
      rw [he]
      have hbl := (base_lt c hc3).1
      rw [hpt c hcl, hpt _ hbl]
      rw [hpt c hcl] at hD
      rw [hkC hb, ← hD]
      exact SBase.base_term c hc3 T R hR _ rfl e (by rw [hD]; exact heD0))
  rw [he] at hss
  -- the source part
  have hlen := (SSrc.curvatureList_get _ _ weights.length 285 ks hk).1
  obtain ⟨hmarg, _⟩ := ActualSourceCurvatures.actual_scanned_curvature_margin env hrun T L weights relief
    last hkey hN hT hw hs ks hk
  have hhalf : 0 < halfMass T := by
    unfold halfMass
    exact Scores.div_pos' (by unfold nu; decide +kernel) (by have := Rat.natCast_pos.mpr hT; grind)
  have hk0 : ∀ i, i < weights.length → 0 ≤ ks.getD i 0 := by
    intro i hi
    have hm : ks.getD i 0 ∈ ks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp
    have := hmarg _ hm; exact Rat.le_of_lt (by grind)
  have hsp := SSrc.source_part weights.length S hSn pos (fun z => kap pos u lf z (nb z)) sel
    (sourceHeights T L weights (initialBits T weights.length L)) ks hsel (sourceHeights_length _ _ _ _) hlen e (pos c)
    (by rw [hD]; grind) hg3 hg4
    (fun i hi => by rw [hposS i hi, SSrc.sample_y T L weights _ i hi])
    (fun i hi => by rw [SSrc.sample_y T L weights _ i hi]; exact (src_y_bounds _ T L i hN hT (by omega)).1)
    (fun i hi => by
      rw [SSrc.sample_y T L weights _ i hi]
      have := (src_y_bounds _ T L i hN hT (by omega)).2; grind)
    hkp hk0 hown
  rw [hD] at hsp
  -- Lemma 4.4 with the Lean reference
  have hq := Loads.lemma44_root_lean env hrun T L weights relief last hkey hN hT hw hs ks hk sel
    (ConvexUnfolding.SectionI.ReliefSelection.baselineLoad c) hload eD e.2
    (qS pos u lf nb S e (pos c)) (by grind) (by grind) (by grind) (by
      rw [nu_RS, eta_eq] at hss
      unfold qS at hss ⊢
      grind)
  exact hq

/-- **`q(X_2) < −ν/(64T)`** as soon as one source lies in `Desc(X_2)`. -/
theorem hqx_root2 (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output) (href : Con.reference H x = some o)
    (env : List Node) (hrun : run [] MacroCircuitData.program = some env) (T L : Nat) (weights : List Nat)
    (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief) = some last)
    (hN : 0 < weights.length) (hT : 0 < T) (hw : ∀ w, w ∈ weights → 0 < w)
    (hs : weights.sum = 3*T) (ks : List Rat)
    (hk : ActualSourceCurvatures.curvatureList
      (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length = some ks)
    (y : Nat) (hcand : y ∈ G4.candidates 2) (S : List Nat) (hSn : S.Nodup)
    (hshape : ∀ z ∈ S, z = 2 ∨ MC.Src weights.length z ∨ z = L43.baseOf 2 ∨ G4.isHelper (G4.guardOf 2) z = true)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat) (nb : Nat → List Nat)
    (hpos : ∀ v, v < 285 → pos v = Ext.refP o v)
    (hposS : ∀ i, i < weights.length → pos (285 + i) = (1/2, literalSourceY weights.length T L i))
    (hhelp : ∀ z ∈ S, G4.isHelper (G4.guardOf 2) z = true → 0 ≤ kap pos u lf z (nb z))
    (hkp : ∀ i, i < weights.length → 285 + i ∈ S → kap pos u lf (285 + i) (nb (285 + i)) = ks.getD i 0)
    (i0 : Nat) (hi0 : i0 < weights.length) (hin : 285 + i0 ∈ S)
    (R : Rat) (hR : R * R ≤ ConvexUnfolding.SectionI.ReliefSelection.baselineFactor 2 *
      ConvexUnfolding.SectionI.ReliefSelection.desired 2 T)
    (hkC : L43.baseOf 2 ∈ S → kap pos u lf (L43.baseOf 2) (nb (L43.baseOf 2)) =
      R * R / ConvexUnfolding.SectionI.ReliefSelection.baselineFactor 2) :
    qS pos u lf nb S (sub (pos y) (pos 2)) (pos 2) < -((nu/(T:Rat))/64) := by
  have hc3 : (2:Nat) = 0 ∨ (2:Nat) = 1 ∨ (2:Nat) = 2 := by omega
  have hpt : ∀ v, v < 285 → pos v = G4.pt v := fun v hv => (hpos v hv).trans (RG4.refP_pt H x src hx o href v hv)
  have hyl : y < 285 := RG4.helper_lt 2 hc3 y (List.mem_filter.mp (by unfold G4.candidates at hcand; exact hcand)).2
  obtain ⟨hg1, _, _, _⟩ := G4.g4_spec 2 hc3 y hcand
  simp only [dotG, subG] at hg1
  have hmu : G4.mu 2 = 1/16 := by unfold G4.mu; rfl
  rw [hmu] at hg1
  rw [← hpt y hyl, ← hpt 2 (by omega)] at hg1
  generalize he : sub (pos y) (pos 2) = e at hg1 ⊢
  generalize hD : dot e (sub G4.O (pos 2)) = eD at hg1
  have heD0 : 0 < eD := by grind
  have hBnn : 0 ≤ ConvexUnfolding.SectionI.ReliefSelection.nu *
      (ConvexUnfolding.SectionI.ReliefSelection.baselineLoad 2 : Rat) + ConvexUnfolding.SectionI.ReliefSelection.eta T := by
    rw [nu_RS, eta_eq]
    have hn : 0 < nu := by unfold nu; decide +kernel
    have hw0 : 0 < nu/(T:Rat) := Scores.div_pos' hn (Rat.natCast_pos.mpr hT)
    show 0 ≤ nu * ((0:Nat):Rat) + nu/(T:Rat)/64
    grind
  have hss := SS.score_split H x src hx o href weights.length 2 y hc3 S hSn hshape hcand pos u lf nb hpos hhelp
    ((ConvexUnfolding.SectionI.ReliefSelection.nu * (ConvexUnfolding.SectionI.ReliefSelection.baselineLoad 2 : Rat) +
      ConvexUnfolding.SectionI.ReliefSelection.eta T) * eD)
    (Rat.mul_nonneg hBnn (Rat.le_of_lt heD0)) (by
      intro hb
      rw [he]
      have hbl := (base_lt 2 hc3).1
      rw [hpt 2 (by omega), hpt _ hbl]
      rw [hpt 2 (by omega)] at hD
      rw [hkC hb, ← hD]
      exact SBase.base_term 2 hc3 T R hR _ rfl e (by rw [hD]; exact heD0))
  rw [he] at hss
  have hlen := (SSrc.curvatureList_get _ _ weights.length 285 ks hk).1
  obtain ⟨hmarg, _⟩ := ActualSourceCurvatures.actual_scanned_curvature_margin env hrun T L weights relief
    last hkey hN hT hw hs ks hk
  have hmem : ∀ i, i < weights.length → ks.getD i 0 ∈ ks := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp
  have hhalf : 0 < halfMass T := by
    unfold halfMass
    exact Scores.div_pos' (by unfold nu; decide +kernel) (by have := Rat.natCast_pos.mpr hT; grind)
  have hk0 : ∀ i, i < weights.length → 0 ≤ ks.getD i 0 := fun i hi =>
    Rat.le_of_lt (by have := hmarg _ (hmem i hi); grind)
  have hp2 : pos 2 = (1/2, rootY) := (hpt 2 (by omega)).trans pt2
  rw [hp2] at hss hD
  have hsp := SSrc.source_part2 weights.length S hSn pos (fun z => kap pos u lf z (nb z))
    (sourceHeights T L weights (initialBits T weights.length L)) ks e rootY fixed_center_bounds.2
    (by rw [hD]; exact heD0)
    (fun i hi => by rw [hposS i hi, SSrc.sample_y T L weights _ i hi])
    (fun i hi => by rw [SSrc.sample_y T L weights _ i hi]; exact (src_y_bounds _ T L i hN hT (by omega)).2)
    hkp hk0 i0 hi0 hin
  rw [hD] at hsp
  have hK := hmarg _ (hmem i0 hi0)
  have hhm : halfMass T = (nu/(T:Rat))/2 := by
    unfold halfMass; simp only [Rat.div_def, Rat.inv_mul_rev]; grind
  have hw0 : 0 < nu/(T:Rat) := Scores.div_pos' (by unfold nu; decide +kernel) (Rat.natCast_pos.mpr hT)
  rw [hp2]
  refine Scores.lemma44_x2 (nu/(T:Rat)) (ks.getD i0 0) eD _ hw0 (by grind) hg1 ?_
  rw [nu_RS, eta_eq] at hss
  show qS pos u lf nb S e (1/2, rootY) ≤ _
  unfold qS at hss ⊢
  have e0 : ((ConvexUnfolding.SectionI.ReliefSelection.baselineLoad 2 : Nat) : Rat) = 0 := rfl
  rw [e0] at hss
  grind

end ConvexUnfolding.SectionI.Fib.SRoot
