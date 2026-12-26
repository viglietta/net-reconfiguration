module

public import ConvexUnfolding.Nets.Fibers.FootprintG4
public import ConvexUnfolding.Nets.Exterior.ExteriorDecode
public import ConvexUnfolding.Nets.Fibers.ReachTools

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# AMB Lemma 4.3 (descendants of a root) on the actual upper footprint

AMB Lemma 4.3: in the upper cut forest of an accepted mask, the parent edge of the root `X_c`
is an interior edge of its own guard, and `Desc(X_c)` consists of `X_c`, the sources owned by
`c`, helpers of that guard and possibly the baseline vertex `C_c`.

**Formal setting.** `K u v` is "the upper edge `uv` is cut" (any symmetric relation). For the
parent edge `X_c y`, `Desc K x y w` means that `w` is reachable from `x` by cut edges other than
`xy`. The *saturated topology* of an accepted mask (AMB Lemma 4.1, which uses **H1**, and
Lemma 4.2) enters only through two hypotheses: `hfree` (no stop vertex — rim vertex, and for
`c = 2` the corner `9` — lies in `Desc`, i.e. `X_c y` is the edge towards the rim) and `hreach`
(the cut component of `X_c` contains a rim vertex). H1C has not yet published a statement of
H1; these two hypotheses are exactly the consequences of Lemma 4.1 used here, so the theorem is
parametric in H1 through them. The decoded-exterior facts used are D1 (`hreq`: required edges
are retained), D2+D4 (`hC`: the only cut edge at `C_c` is `X_cC_c`) and Lemma 3.6.2 (`hXsrc`,
`hS`: cut source edges join vertices of equal owner).

Proved:
* `closure`, `split_reach`, `exclusion`: generic facts about reachability without one edge;
* `lemma43`: for any `K`, the parent `y` is a helper of the own guard, and every `w ∈ Desc` is
  `X_c`, an owned source, `C_c` or a helper of the own guard (abstract neighbour hypotheses);
* `dataX0..2`, `dataH0..2`, `base_vals` (`decide +kernel` on the inherited footprint `ExteriorMesh.extFaces0`, the
  `required0` list, `baselineRows` and the guards): every neighbour of `X_c` in an upper
  source-free face is a required neighbour, `C_c` or a helper of the own guard; every upper
  face containing a helper of guard `c` is a face of guard `c`; the other corners of the guard
  are stop vertices (rim vertices `3..8`, or `9`);
* `lemma43_mesh`: `lemma43` with the neighbour hypotheses at `X_c` and at helpers derived from
  the data theorems, D1 and the hypothesis that every cut edge at `X_c` or at a helper is an upper edge;
  the parent is then a **G4 candidate** (`G4.candidates c`), so `G4.g4_spec` applies to it.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.L43

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Fib.G4

/-! ## Generic reachability without one edge -/

/-- `K` without the edge `{x, y}`. -/
def avoid (K : Nat → Nat → Prop) (x y : Nat) (u v : Nat) : Prop :=
  K u v ∧ ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x))

/-- Descendants of `x` with respect to its parent edge `xy`. -/
def Desc (K : Nat → Nat → Prop) (x y : Nat) (w : Nat) : Prop := Reach (avoid K x y) x w

theorem closure {K : Nat → Nat → Prop} {x y : Nat} (S Stop : Nat → Prop) (hx : S x)
    (hcl : ∀ u v, S u → avoid K x y u v → S v ∨ Stop v)
    (hfree : ∀ w, Desc K x y w → ¬ Stop w) : ∀ w, Desc K x y w → S w := by
  intro w hw
  induction hw with
  | refl => exact hx
  | step hr hij ih =>
    rcases hcl _ _ ih hij with h | h
    · exact h
    · exact absurd h (hfree _ (Reach.step hr hij))

theorem split_reach {K : Nat → Nat → Prop} {x y r : Nat} (h : Reach K x r) :
    Reach (avoid K x y) x r ∨ Reach (avoid K x y) y r := by
  induction h with
  | refl => exact Or.inl Reach.refl
  | @step i j _ hij ih =>
    by_cases he : (i = x ∧ j = y) ∨ (i = y ∧ j = x)
    · rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr Reach.refl
      · exact Or.inl Reach.refl
    · rcases ih with h | h
      · exact Or.inl (Reach.step h ⟨hij, he⟩)
      · exact Or.inr (Reach.step h ⟨hij, he⟩)

/-- A neighbour `y` whose side is trapped in a stop-free set `T` (that can only leave to `x`)
cannot be the parent of `x` when the cut component of `x` contains a stop vertex. -/
theorem exclusion {K : Nat → Nat → Prop} {x y : Nat} (T Stop : Nat → Prop) (hy : T y)
    (hT : ∀ u v, T u → avoid K x y u v → T v ∨ v = x) (hTs : ∀ v, T v → ¬ Stop v)
    (hfree : ∀ w, Desc K x y w → ¬ Stop w) (hreach : ∃ r, Stop r ∧ Reach K x r) : False := by
  obtain ⟨r, hr, hxr⟩ := hreach
  have side : ∀ w, Reach (avoid K x y) y w → T w ∨ Desc K x y w := by
    intro w hw
    induction hw with
    | refl => exact Or.inl hy
    | @step i j _ hij ih =>
      rcases ih with h | h
      · rcases hT _ _ h hij with h' | h'
        · exact Or.inl h'
        · subst h'; exact Or.inr Reach.refl
      · exact Or.inr (Reach.step h hij)
  rcases split_reach (y := y) hxr with h | h
  · exact hfree r h hr
  · rcases side r h with h' | h'
    · exact hTs r h' hr
    · exact hfree r h' hr

/-! ## Lemma 4.3, abstract neighbour form -/

/-- **AMB Lemma 4.3 (abstract).** The parent is neither an owned source nor `C_c`, hence a
helper; the descendants lie in `{X_c} ∪ owned sources ∪ {C_c} ∪ helpers`. -/
theorem lemma43 (K : Nat → Nat → Prop) (c Cc y : Nat) (Src : Nat → Prop) (own : Nat → Nat)
    (Help Stop : Nat → Prop)
    (hX : ∀ v, K c v → (Src v ∧ own v = c) ∨ v = Cc ∨ Help v)
    (hS : ∀ u v, Src u → own u = c → K u v → (Src v ∧ own v = c) ∨ v = c)
    (hC : ∀ v, K Cc v → v = c)
    (hH : ∀ u v, Help u → K u v → Help v ∨ v = c ∨ Stop v)
    (hnS : ∀ v, Src v → ¬ Stop v) (hnC : ¬ Stop Cc)
    (hpar : K c y) (hfree : ∀ w, Desc K c y w → ¬ Stop w) (hreach : ∃ r, Stop r ∧ Reach K c r) :
    ¬ (Src y ∧ own y = c) ∧ y ≠ Cc ∧ Help y ∧
      ∀ w, Desc K c y w → w = c ∨ (Src w ∧ own w = c) ∨ w = Cc ∨ Help w := by
  have hT : ∀ u v, ((Src u ∧ own u = c) ∨ u = Cc) → avoid K c y u v →
      ((Src v ∧ own v = c) ∨ v = Cc) ∨ v = c := by
    intro u v hu huv
    rcases hu with ⟨hsu, hou⟩ | rfl
    · rcases hS u v hsu hou huv.1 with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · exact Or.inr (hC v huv.1)
  have hTs : ∀ v, ((Src v ∧ own v = c) ∨ v = Cc) → ¬ Stop v := by
    intro v hv
    rcases hv with ⟨hsv, _⟩ | rfl
    · exact hnS v hsv
    · exact hnC
  have h1 : ¬ (Src y ∧ own y = c) := fun hy =>
    exclusion (K := K) (x := c) (y := y) _ Stop (Or.inl hy) hT hTs hfree hreach
  have h2 : y ≠ Cc := fun hy =>
    exclusion (K := K) (x := c) (y := y) _ Stop (Or.inr hy) hT hTs hfree hreach
  have h3 : Help y := by
    rcases hX y hpar with hy | hy | hy
    · exact absurd hy h1
    · exact absurd hy h2
    · exact hy
  refine ⟨h1, h2, h3, ?_⟩
  refine closure (K := K) (x := c) (y := y)
    (fun w => w = c ∨ (Src w ∧ own w = c) ∨ w = Cc ∨ Help w) Stop (Or.inl rfl) ?_ hfree
  intro u v hu huv
  rcases hu with rfl | ⟨hsu, hou⟩ | rfl | hhu
  · rcases hX v huv.1 with h | h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
  · rcases hS u v hsu hou huv.1 with h | h
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inl (hC v huv.1))
  · rcases hH u v hhu huv.1 with h | h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

/-! ## The footprint data -/

/-- Upper source-free faces (labels `< 285`, independent of `N`). -/
def upperFaces : List (Nat × Nat × Nat) := ExteriorMesh.extFaces0.take 561

def inFace (f : Nat × Nat × Nat) (v : Nat) : Bool := f.1 == v || f.2.1 == v || f.2.2 == v

/-- `uv` is an edge of an upper source-free face. -/
def UpEdge (u v : Nat) : Prop := u ≠ v ∧ ∃ f, f ∈ upperFaces ∧ inFace f u = true ∧ inFace f v = true

/-- The baseline vertex of root `c` (inherited `baselineRows`). -/
def baseOf (c : Nat) : Nat := (ExteriorDecode.baselineRows.getD c (0,0)).2

/-- `{c, v}` is a required (compulsory) edge. -/
def reqNbr (c v : Nat) : Bool := ExteriorDecode.required0.contains (min c v, max c v)

/-- Stop vertices: rim vertices `3..8` and the corner `9`. -/
def stopB (v : Nat) : Bool := decide (3 ≤ v) && decide (v ≤ 9)

/-- Neighbours of `X_c` in upper source-free faces are required neighbours, `C_c` or helpers. -/
def dataX (c : Nat) : Bool :=
  upperFaces.all (fun f => !(inFace f c) ||
    [f.1, f.2.1, f.2.2].all (fun v => v == c || reqNbr c v || v == baseOf c || isHelper (guardOf c) v))

/-- Faces with a helper of guard `c` lie in guard `c`; the other corners are stop vertices. -/
def dataH (c : Nat) : Bool :=
  upperFaces.all (fun f => !([f.1, f.2.1, f.2.2].any (isHelper (guardOf c))) ||
    [f.1, f.2.1, f.2.2].all (inG (guardOf c))) &&
  [(guardOf c).corners.1, (guardOf c).corners.2.1, (guardOf c).corners.2.2].all
    (fun v => v == c || stopB v)

theorem dataX0 : dataX 0 = true := by decide +kernel
theorem dataX1 : dataX 1 = true := by decide +kernel
theorem dataX2 : dataX 2 = true := by decide +kernel
theorem dataH0 : dataH 0 = true := by decide +kernel
theorem dataH1 : dataH 1 = true := by decide +kernel
theorem dataH2 : dataH 2 = true := by decide +kernel
theorem base_vals : baseOf 0 = 78 ∧ baseOf 1 = 79 ∧ baseOf 2 = 148 := by decide +kernel

theorem dataX_c (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) : dataX c = true := by
  rcases hc with rfl | rfl | rfl
  · exact dataX0
  · exact dataX1
  · exact dataX2

theorem dataH_c (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) : dataH c = true := by
  rcases hc with rfl | rfl | rfl
  · exact dataH0
  · exact dataH1
  · exact dataH2

theorem dataX_spec (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (v : Nat) (h : UpEdge c v) :
    reqNbr c v = true ∨ v = baseOf c ∨ isHelper (guardOf c) v = true := by
  have hx : dataX c = true := dataX_c c hc
  obtain ⟨hne, f, hf, hcf, hvf⟩ := h
  have := List.all_eq_true.mp hx f hf
  simp only [hcf, Bool.not_true, Bool.false_or] at this
  have hv : v ∈ [f.1, f.2.1, f.2.2] := by
    unfold inFace at hvf
    simp only [Bool.or_eq_true, beq_iff_eq] at hvf
    rcases hvf with (h | h) | h <;> simp [h]
  have := List.all_eq_true.mp this v hv
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with ((h | h) | h) | h
  · exact absurd h.symm hne
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem dataH_spec (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (u v : Nat)
    (hu : isHelper (guardOf c) u = true) (h : UpEdge u v) :
    isHelper (guardOf c) v = true ∨ v = c ∨ stopB v = true := by
  have hx : dataH c = true := dataH_c c hc
  unfold dataH at hx
  simp only [Bool.and_eq_true] at hx
  obtain ⟨hfaces, hcorners⟩ := hx
  obtain ⟨_, f, hf, huf, hvf⟩ := h
  have hfa := List.all_eq_true.mp hfaces f hf
  have hany : [f.1, f.2.1, f.2.2].any (isHelper (guardOf c)) = true := by
    apply List.any_eq_true.mpr
    refine ⟨u, ?_, hu⟩
    unfold inFace at huf
    simp only [Bool.or_eq_true, beq_iff_eq] at huf
    rcases huf with (h | h) | h <;> simp [h]
  simp only [hany, Bool.not_true, Bool.false_or] at hfa
  have hv : v ∈ [f.1, f.2.1, f.2.2] := by
    unfold inFace at hvf
    simp only [Bool.or_eq_true, beq_iff_eq] at hvf
    rcases hvf with (h | h) | h <;> simp [h]
  have hg := List.all_eq_true.mp hfa v hv
  unfold inG at hg
  simp only [Bool.or_eq_true, beq_iff_eq] at hg
  rcases hg with ((h | h) | h) | h
  · have := List.all_eq_true.mp hcorners (guardOf c).corners.1 (by simp)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h ▸ h'))
  · have := List.all_eq_true.mp hcorners (guardOf c).corners.2.1 (by simp)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h ▸ h'))
  · have := List.all_eq_true.mp hcorners (guardOf c).corners.2.2 (by simp)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h ▸ h'))
  · exact Or.inl h

/-! ## Lemma 4.3 on the actual footprint -/

/-- **AMB Lemma 4.3 on the actual upper footprint**, `c ∈ {0,1,2}`. `K` is the cut relation of
the upper disk of a mask; `SrcEdge` are the source-patch edges. Hypotheses: every cut edge at
`X_c` is an upper source-free edge or a source edge (`hKX`), every cut edge at a helper of the
own guard is an upper source-free edge (`hKH`, helpers lie in no other face); D1 (`hreq`),
D2+D4 (`hC`), Lemma 3.6.2 (`hXsrc`, `hS`); saturation (Lemma 4.1, from H1): `hfree`, `hreach`
with stop set `stopB` (rim vertices and `9`; for `c = 2`, `9 ∉ Desc(X_2)` is Lemma 3.8.1).
Conclusion: the parent `y` is a G4 candidate and `Desc(X_c) ⊆ {X_c} ∪ owned sources ∪ {C_c} ∪
helpers`. -/
theorem lemma43_mesh (K : Nat → Nat → Prop) (c y : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (Src : Nat → Prop) (own : Nat → Nat) (SrcEdge : Nat → Nat → Prop)
    (hKX : ∀ v, K c v → UpEdge c v ∨ SrcEdge c v)
    (hKH : ∀ u v, isHelper (guardOf c) u = true → K u v → UpEdge u v)
    (hreq : ∀ v, reqNbr c v = true → ¬ K c v)
    (hXsrc : ∀ v, K c v → SrcEdge c v → Src v ∧ own v = c)
    (hS : ∀ u v, Src u → own u = c → K u v → (Src v ∧ own v = c) ∨ v = c)
    (hC : ∀ v, K (baseOf c) v → v = c)
    (hnS : ∀ v, Src v → stopB v = false)
    (hpar : K c y) (hfree : ∀ w, Desc K c y w → stopB w = false)
    (hreach : ∃ r, stopB r = true ∧ Reach K c r) :
    y ∈ candidates c ∧
    ∀ w, Desc K c y w → w = c ∨ (Src w ∧ own w = c) ∨ w = baseOf c ∨ isHelper (guardOf c) w = true := by
  have hbase : stopB (baseOf c) = false := by
    obtain ⟨hb0, hb1, hb2⟩ := base_vals
    rcases hc with rfl | rfl | rfl
    · rw [hb0]; decide
    · rw [hb1]; decide
    · rw [hb2]; decide
  have hX : ∀ v, K c v → (Src v ∧ own v = c) ∨ v = baseOf c ∨ isHelper (guardOf c) v = true := by
    intro v hv
    rcases hKX v hv with h | h
    · rcases dataX_spec c hc v h with h' | h' | h'
      · exact absurd hv (hreq v h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · exact Or.inl (hXsrc v hv h)
  have hH : ∀ u v, isHelper (guardOf c) u = true → K u v →
      isHelper (guardOf c) v = true ∨ v = c ∨ stopB v = true :=
    fun u v hu huv => dataH_spec c hc u v hu (hKH u v hu huv)
  obtain ⟨hnsrc, _, hy, hdesc⟩ := lemma43 K c (baseOf c) y Src own (fun v => isHelper (guardOf c) v = true)
    (fun v => stopB v = true) hX hS hC hH
    (fun v hv h => by rw [hnS v hv] at h; exact Bool.false_ne_true h)
    (by rw [hbase]; exact Bool.false_ne_true) hpar
    (fun w hw h => by rw [hfree w hw] at h; exact Bool.false_ne_true h) hreach
  refine ⟨?_, hdesc⟩
  -- the parent edge is an upper source-free edge at `X_c` between `X_c` and a helper
  rcases hKX y hpar with h | h
  · obtain ⟨hne, f, hf, hcf, hyf⟩ := h
    have hfg : [f.1, f.2.1, f.2.2].all (inG (guardOf c)) = true := by
      have hx : dataH c = true := dataH_c c hc
      unfold dataH at hx
      simp only [Bool.and_eq_true] at hx
      have hfa := List.all_eq_true.mp hx.1 f hf
      have hany : [f.1, f.2.1, f.2.2].any (isHelper (guardOf c)) = true := by
        apply List.any_eq_true.mpr
        refine ⟨y, ?_, hy⟩
        unfold inFace at hyf
        simp only [Bool.or_eq_true, beq_iff_eq] at hyf
        rcases hyf with (h | h) | h <;> simp [h]
      simpa [hany] using hfa
    unfold candidates
    simp only [List.mem_filter, List.mem_flatMap]
    refine ⟨⟨f, ?_, ?_⟩, hy⟩
    · refine ⟨hf, ?_⟩
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hfg
      obtain ⟨g1, g2, g3⟩ := hfg
      unfold inFace at hcf
      simp only [g1, g2, g3, Bool.true_and]
      simpa [Bool.or_eq_true, beq_iff_eq] using hcf
    · unfold inFace at hyf
      simp only [Bool.or_eq_true, beq_iff_eq] at hyf
      rcases hyf with (h | h) | h <;> simp [h]
  · exact absurd (hXsrc y hpar h) hnsrc

end ConvexUnfolding.SectionI.Fib.L43
