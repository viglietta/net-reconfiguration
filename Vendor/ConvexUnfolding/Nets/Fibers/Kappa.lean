module

public import ConvexUnfolding.Nets.Fibers.Star
public import ConvexUnfolding.Nets.Fibers.ScoreRoot

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `κ` of a source in FIB4b's disk data is the scanned source curvature; positions of a bad block

FIB4b's source disk data use `nb = DS.nbS N` and `lf = gi ∘ DS.lfP N rest` (`gi`: full-mesh face
index → tree index). FIB4a's `SSrc.kap_source` identifies `kap` with the scanned curvature
for any `lf` that agrees with a face-index map `fid` on the star faces.

Proved (every `N`, every source `A_i`, `i < N`):
* `nbS_srcNb`: `DS.nbS N (285+i) = SSrc.srcNb N i`;
* `faceIdx`, `lfP_star` (`hlf` of `kap_source`): on every face `f` of the scanned star of `A_i` and every
  directed edge of `f` at `A_i`, `DS.lfP N rest a b = faceIdx N f` (`faceIdx`: `(·,0,A_j) ↦ 2j`,
  `(1,·,A_j) ↦ 2j+1`, `(0,1,A_{N−1}) ↦ 2N`, the full-mesh source-face numbering);
* `kap_scan`: **`kap … (285+i) (DS.nbS N (285+i)) = ks[i]`** for `lf = gi ∘ DS.lfP N rest`, given TT's
  first-order field on the star (`hg`: gradient of tree face `gi (faceIdx N f)` is the dictionary
  gradient of `f`; `hsq`, `hdec`, `hgc` as in `Hol.kap_gradient`);
* `hkappa`: **`halfMass T < κ_L`** (the hypothesis `hκ` of `CB.cutCore_badBlock`), from `kap_scan` and
  `actual_scanned_curvature_margin`;
* `pos_badBlock`: from the two position hypotheses of FIB4a's root theorems (`hpos`: fixed labels at
  `Ext.refP o`; `hposS`: `pos (285+i) = (1/2, literalSourceY N T L i)`), the positions assumed by
  `CB.cutCore_badBlock`: `hpU`, `hpL` with `O_x = 1/2`, `hpR` with `r_x ∈ {0, 1}` and `hrx`.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.KP

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionC
open HistoryPlan KeyedInterpreter SourceReferenceGradients SourceFanGeometry
  SourceCurvatureCycle SourceConstructor SourceFinitePrecision SourcePlacement SourcePlacementInputs
  CircuitProgram FixedAssociation SourceMassBounds SourceMomentBounds SourceCurvatureMargin
  SourceTargets SourceTargetBounds SourcePrecisionBudget CircuitBounds DyadicBounds
open ConvexUnfolding.SectionD ConvexUnfolding.SectionD.SourceOverlay ConvexUnfolding.SectionD.SourceReferenceSplice
open ConvexUnfolding.SectionD.SourceIncidence ConvexUnfolding.SectionD.DirectedSourceCorners

theorem nbS_srcNb (N i : Nat) : DS.nbS N (285+i) = SSrc.srcNb N i := by
  unfold DS.nbS SSrc.srcNb DS.prevS SSrc.srcPrev
  by_cases h0 : i = 0
  · subst h0
    by_cases h : 1 < N
    · simp [h, show 286 < 285 + N by omega]
    · simp [h, show ¬ 286 < 285 + N by omega]
  · simp only [show ¬ (285 + i = 285) by omega, h0, ite_false, show 285 + i - 1 = 284 + i by omega,
      show 285 + i + 1 = 286 + i by omega]
    by_cases h : i + 1 < N
    · simp only [show 286 + i < 285 + N by omega, h, ite_true]
    · simp only [show ¬ (286 + i < 285 + N) by omega, h, ite_false]

theorem srcPrev_eq (i : Nat) : SSrc.srcPrev i = DS.prevS (285+i) := by
  unfold SSrc.srcPrev DS.prevS
  by_cases h0 : i = 0
  · subst h0; simp
  · simp only [h0, ite_false, show ¬ (285 + i = 285) by omega]; omega

/-- Full-mesh index of a source face from its labels. -/
def faceIdx (N : Nat) (f : Labels) : Nat :=
  if f.1 = 0 ∧ f.2.1 = 1 then 2*N else if f.2.1 = 0 then 2*(f.2.2-285) else 2*(f.2.2-285)+1

/-- **`hlf` of `SSrc.kap_source` for `DS.lfP`.** -/
theorem lfP_star (N : Nat) (rest : Nat → Nat → Nat) (i : Nat) (hi : i < N) :
    ∀ f ∈ incident (fullLabels N) (285 + i), ∀ a b, directedEdge a b f = true →
      (a = 285 + i ∨ b = 285 + i) → DS.lfP N rest a b = faceIdx N f := by
  intro f hf a b hd hab
  rw [SSrc.incident_src N i hi, srcPrev_eq] at hf
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := DS.star_faces N rest i hi
  have hp := BE.prevS_lt i
  have hp2 : 2 ≤ DS.prevS (285+i) := by unfold DS.prevS; split <;> omega
  generalize DS.prevS (285+i) = p at hf h5 h6 hp hp2
  unfold currentStar at hf
  split at hf
  · have hl : i + 1 = N := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> unfold directedEdge at hd <;> simp only [decide_eq_true_eq] at hd <;>
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold faceIdx <;>
      first
        | (exfalso; omega)
        | ((rw [h1]; dsimp only; repeat' split) <;> omega)
        | ((rw [h2]; dsimp only; repeat' split) <;> omega)
        | ((rw [h3]; dsimp only; repeat' split) <;> omega)
        | ((rw [h4]; dsimp only; repeat' split) <;> omega)
        | ((rw [h5]; dsimp only; repeat' split) <;> omega)
        | ((rw [h6]; dsimp only; repeat' split) <;> omega)
  · have h7' := h7 (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> unfold directedEdge at hd <;> simp only [decide_eq_true_eq] at hd <;>
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold faceIdx <;>
      first
        | (exfalso; omega)
        | ((rw [h1]; dsimp only; repeat' split) <;> omega)
        | ((rw [h2]; dsimp only; repeat' split) <;> omega)
        | ((rw [h3]; dsimp only; repeat' split) <;> omega)
        | ((rw [h4]; dsimp only; repeat' split) <;> omega)
        | ((rw [h5]; dsimp only; repeat' split) <;> omega)
        | ((rw [h6]; dsimp only; repeat' split) <;> omega)
        | ((rw [h7'.1]; dsimp only; repeat' split) <;> omega)
        | ((rw [h7'.2]; dsimp only; repeat' split) <;> omega)

/-- **`κ` of a source in FIB4b's disk data is the scanned curvature.** -/
theorem kap_scan (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (rest : Nat → Nat → Nat)
    (gi : Nat → Nat) (state : State) (N : Nat) (ks : List Rat)
    (hk : ActualSourceCurvatures.curvatureList state (fullLabels N) 285 N = some ks)
    (i : Nat) (hi : i < N) (g : Nat → Point Rat) (ωk : Nat → Rat)
    (hg : ∀ f ∈ incident (fullLabels N) (285 + i), g (gi (faceIdx N f)) = ConvexUnfolding.SectionD.SourceReferenceRows.dictionaryGradient state f)
    (hsq : ∀ w ∈ DS.nbS N (285 + i), sq (sub (pos w) (pos (285 + i))) ≠ 0)
    (hdec : ∀ w ∈ DS.nbS N (285 + i), ∀ F,
      (F = gi (DS.lfP N rest (285 + i) w) ∨ F = gi (DS.lfP N rest w (285 + i))) →
      sub (u F w) (u F (285 + i)) =
        add (smul (dot (g F) (sub (pos w) (pos (285 + i))) / 2) (g F))
          (smul (ωk F) (J (sub (pos w) (pos (285 + i))))))
    (hgc : ∀ w ∈ DS.nbS N (285 + i), dot (g (gi (DS.lfP N rest (285 + i) w))) (sub (pos w) (pos (285 + i))) =
      dot (g (gi (DS.lfP N rest w (285 + i)))) (sub (pos w) (pos (285 + i)))) :
    kap pos u (fun a b => gi (DS.lfP N rest a b)) (285 + i) (DS.nbS N (285 + i)) = ks.getD i 0 := by
  rw [nbS_srcNb] at hsq hdec hgc ⊢
  exact SSrc.kap_source pos u (fun a b => gi (DS.lfP N rest a b)) state N ks hk i hi
    (fun f => gi (faceIdx N f)) g ωk
    (fun f hf a b hd hab => by show gi (DS.lfP N rest a b) = gi (faceIdx N f); rw [lfP_star N rest i hi f hf a b hd hab]) hg hsq hdec hgc

/-- **`hκ` of `CB.cutCore_badBlock`**: `κ_L > ν/(2T)` from the scanned curvature margin. -/
theorem hkappa (env : List Node) (hrun : run [] MacroCircuitData.program = some env) (T L : Nat)
    (weights : List Nat) (relief : Nat → Rat) (last : State)
    (hkey : KeyedInterpreter.history (MacroStores.initial env weights.length)
      (fixedOperations weights.length relief) = some last)
    (hN : 0 < weights.length) (hT : 0 < T) (hw : ∀ w, w ∈ weights → 0 < w)
    (hs : weights.sum = 3*T) (ks : List Rat)
    (hk : ActualSourceCurvatures.curvatureList
      (macroOverlay last T L weights (initialBits T weights.length L))
      (fullLabels weights.length) 285 weights.length = some ks)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (rest : Nat → Nat → Nat) (gi : Nat → Nat)
    (i : Nat) (hi : i < weights.length) (g : Nat → Point Rat) (ωk : Nat → Rat)
    (hg : ∀ f ∈ incident (fullLabels weights.length) (285 + i), g (gi (faceIdx weights.length f)) =
      ConvexUnfolding.SectionD.SourceReferenceRows.dictionaryGradient (macroOverlay last T L weights (initialBits T weights.length L)) f)
    (hsq : ∀ w ∈ DS.nbS weights.length (285 + i), sq (sub (pos w) (pos (285 + i))) ≠ 0)
    (hdec : ∀ w ∈ DS.nbS weights.length (285 + i), ∀ F,
      (F = gi (DS.lfP weights.length rest (285 + i) w) ∨ F = gi (DS.lfP weights.length rest w (285 + i))) →
      sub (u F w) (u F (285 + i)) =
        add (smul (dot (g F) (sub (pos w) (pos (285 + i))) / 2) (g F))
          (smul (ωk F) (J (sub (pos w) (pos (285 + i))))))
    (hgc : ∀ w ∈ DS.nbS weights.length (285 + i),
      dot (g (gi (DS.lfP weights.length rest (285 + i) w))) (sub (pos w) (pos (285 + i))) =
      dot (g (gi (DS.lfP weights.length rest w (285 + i)))) (sub (pos w) (pos (285 + i)))) :
    halfMass T < kap pos u (fun a b => gi (DS.lfP weights.length rest a b)) (285 + i)
      (DS.nbS weights.length (285 + i)) := by
  rw [kap_scan pos u rest gi _ weights.length ks hk i hi g ωk hg hsq hdec hgc]
  obtain ⟨hpos, _⟩ := ActualSourceCurvatures.actual_scanned_curvature_margin env hrun T L weights relief
    last hkey hN hT hw hs ks hk
  have hlen := (SSrc.curvatureList_get _ (fullLabels weights.length) weights.length 285 ks hk).1
  apply hpos
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact List.getElem_mem _

theorem pt0 : G4.pt 0 = (0, 0) ∧ G4.pt 1 = (1, 0) := by
  have h := G4.g4_ok
  unfold G4.g4ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨h0, h1⟩

/-- **The positions assumed by `CB.cutCore_badBlock`**, from FIB4a's two position hypotheses. -/
theorem pos_badBlock (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output) (href : Con.reference H x = some o)
    (pos : Nat → Point Rat) (hpos : ∀ v, v < 285 → pos v = Ext.refP o v) (N T L : Nat)
    (hposS : ∀ i, i < N → pos (285 + i) = (1/2, literalSourceY N T L i)) (k r : Nat) (hk : k + 1 < N)
    (hr : r = 0 ∨ r = 1) :
    pos (285+k) = (1/2, literalSourceY N T L k) ∧ pos (285+k+1) = (1/2, literalSourceY N T L (k+1)) ∧
    ∃ rx : Rat, pos r = (rx, 0) ∧ -1 ≤ rx - 1/2 ∧ rx - 1/2 ≤ 1 := by
  refine ⟨hposS k (by omega), hposS (k+1) hk, ?_⟩
  have hp := fun v hv => (hpos v hv).trans (RG4.refP_pt H x src hx o href v hv)
  rcases hr with rfl | rfl
  · exact ⟨0, (hp 0 (by omega)).trans pt0.1, by decide +kernel, by decide +kernel⟩
  · exact ⟨1, (hp 1 (by omega)).trans pt0.2, by decide +kernel, by decide +kernel⟩

end ConvexUnfolding.SectionI.Fib.KP
