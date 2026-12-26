module

public import ConvexUnfolding.Nets.Fibers.Lemma43

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# AMB Lemma 4.3, revised baseline hypothesis (covers the root `X_2`)

`L43.lemma43` / `L43.lemma43_mesh` assume `hC`: the only cut edge at the baseline vertex `C_c` is
`X_cC_c`. For `c = 0, 1` this is D2 + D4 of `ExteriorDecode.decode`; for `c = 2` D2 does not apply
(the baseline of root 2 is inactive), and D4 alone only says that exactly one of the three spokes
at `C_2 = 148` is cut. The neighbours of `C_2` in the upper disk are `X_2 = 2` and the rim
vertices `6, 7`; for `C_0 = 78` they are `0, 9, 3` and for `C_1 = 79` they are `1, 5, 6`
(`dataC`, `decide +kernel`). This module replaces `hC` by

`hC2 : ∀ v, K C_c v → v = X_c ∨ (Stop v ∧ ∀ v', K C_c v' → v' = v)`

("the cut spoke at `C_c` goes to `X_c`, or it is the unique cut edge at `C_c` and goes to a stop
vertex"), which holds for **every** `c` given only that the cut edges at `C_c` are upper edges and
that exactly one is cut (D4) (`hC2_of_D4`). D2 is not needed.

Proved:
* `lemma43_rev`: the conclusion of `L43.lemma43` under `hC2` (and symmetry of `K`);
* `dataC`, `dataC_spec`: the upper neighbours of `C_c` other than `X_c` are stop vertices;
* `hC2_of_D4`: `hC2` from "cut edges at `C_c` are upper edges" and "at most one cut edge at `C_c`";
* `lemma43_mesh_rev`: `L43.lemma43_mesh` with `hC` replaced by these two D4-type hypotheses, for
  `c ∈ {0, 1, 2}`; the parent is a G4 candidate.

The old statements are kept unchanged in `ConvexUnfolding.Nets.Fibers.Lemma43`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.L43R

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionI.Fib.G4 ConvexUnfolding.SectionI.Fib.L43

/-- **AMB Lemma 4.3 (abstract), revised baseline hypothesis.** -/
theorem lemma43_rev (K : Nat → Nat → Prop) (hsymK : ∀ u v, K u v → K v u)
    (c Cc y : Nat) (Src : Nat → Prop) (own : Nat → Nat) (Help Stop : Nat → Prop)
    (hX : ∀ v, K c v → (Src v ∧ own v = c) ∨ v = Cc ∨ Help v)
    (hS : ∀ u v, Src u → own u = c → K u v → (Src v ∧ own v = c) ∨ v = c)
    (hC2 : ∀ v, K Cc v → v = c ∨ (Stop v ∧ ∀ v', K Cc v' → v' = v))
    (hH : ∀ u v, Help u → K u v → Help v ∨ v = c ∨ Stop v)
    (hnS : ∀ v, Src v → ¬ Stop v) (hnC : ¬ Stop Cc)
    (hpar : K c y) (hfree : ∀ w, Desc K c y w → ¬ Stop w) (hreach : ∃ r, Stop r ∧ Reach K c r) :
    ¬ (Src y ∧ own y = c) ∧ y ≠ Cc ∧ Help y ∧
      ∀ w, Desc K c y w → w = c ∨ (Src w ∧ own w = c) ∨ w = Cc ∨ Help w := by
  have hnX : ¬ Stop c := hfree c Reach.refl
  have h1 : ¬ (Src y ∧ own y = c) := fun hy =>
    exclusion (K := K) (x := c) (y := y) (fun v => Src v ∧ own v = c) Stop hy
      (fun u v hu huv => hS u v hu.1 hu.2 huv.1) (fun v hv => hnS v hv.1) hfree hreach
  have h2 : y ≠ Cc := by
    intro hy
    have hKC : K Cc c := hsymK c Cc (hy ▸ hpar)
    have hCs : ∀ v, K Cc v → v = c := by
      intro v hv
      rcases hC2 v hv with h | ⟨hs, hu⟩
      · exact h
      · exact absurd (hu c hKC ▸ hs) hnX
    have hT : ∀ u v, ((Src u ∧ own u = c) ∨ u = Cc) → avoid K c y u v →
        ((Src v ∧ own v = c) ∨ v = Cc) ∨ v = c := by
      intro u v hu huv
      rcases hu with ⟨hsu, hou⟩ | rfl
      · rcases hS u v hsu hou huv.1 with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · exact Or.inr (hCs v huv.1)
    have hTs : ∀ v, ((Src v ∧ own v = c) ∨ v = Cc) → ¬ Stop v := by
      intro v hv
      rcases hv with ⟨hsv, _⟩ | rfl
      · exact hnS v hsv
      · exact hnC
    exact exclusion (K := K) (x := c) (y := y) _ Stop (Or.inr hy) hT hTs hfree hreach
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
  · rcases hC2 v huv.1 with h | ⟨hs, _⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr hs
  · rcases hH u v hhu huv.1 with h | h | h
    · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

/-! ## The neighbours of the baseline vertices -/

/-- Every upper source-free face at `C_c` has its other corners in `{X_c}` ∪ stop vertices. -/
def dataC (c : Nat) : Bool :=
  upperFaces.all (fun f => !(inFace f (baseOf c)) ||
    [f.1, f.2.1, f.2.2].all (fun v => v == baseOf c || v == c || stopB v))

theorem dataC0 : dataC 0 = true := by decide +kernel
theorem dataC1 : dataC 1 = true := by decide +kernel
theorem dataC2 : dataC 2 = true := by decide +kernel

theorem dataC_spec (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (v : Nat) (h : UpEdge (baseOf c) v) :
    v = c ∨ stopB v = true := by
  have hx : dataC c = true := by
    rcases hc with rfl | rfl | rfl
    · exact dataC0
    · exact dataC1
    · exact dataC2
  obtain ⟨hne, f, hf, hcf, hvf⟩ := h
  have := List.all_eq_true.mp hx f hf
  simp only [hcf, Bool.not_true, Bool.false_or] at this
  have hv : v ∈ [f.1, f.2.1, f.2.2] := by
    unfold inFace at hvf
    simp only [Bool.or_eq_true, beq_iff_eq] at hvf
    rcases hvf with (h | h) | h <;> simp [h]
  have := List.all_eq_true.mp this v hv
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with (h | h) | h
  · exact absurd h.symm hne
  · exact Or.inl h
  · exact Or.inr h

/-- `hC2` from D4-type facts: the cut edges at `C_c` are upper edges and there is at most one. -/
theorem hC2_of_D4 (K : Nat → Nat → Prop) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (hKC : ∀ v, K (baseOf c) v → UpEdge (baseOf c) v)
    (huniq : ∀ v v', K (baseOf c) v → K (baseOf c) v' → v' = v) :
    ∀ v, K (baseOf c) v → v = c ∨ (stopB v = true ∧ ∀ v', K (baseOf c) v' → v' = v) := by
  intro v hv
  rcases dataC_spec c hc v (hKC v hv) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, fun v' hv' => huniq v v' hv hv'⟩

/-! ## Lemma 4.3 on the actual footprint, revised -/

/-- **AMB Lemma 4.3 on the actual upper footprint, revised**, `c ∈ {0, 1, 2}`: as
`L43.lemma43_mesh`, with `hC` replaced by `hKC` (cut edges at `C_c` are upper edges) and `huniq`
(at most one cut edge at `C_c`, from D4), and with `K` symmetric. -/
theorem lemma43_mesh_rev (K : Nat → Nat → Prop) (hsymK : ∀ u v, K u v → K v u)
    (c y : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (Src : Nat → Prop) (own : Nat → Nat) (SrcEdge : Nat → Nat → Prop)
    (hKX : ∀ v, K c v → UpEdge c v ∨ SrcEdge c v)
    (hKH : ∀ u v, isHelper (guardOf c) u = true → K u v → UpEdge u v)
    (hreq : ∀ v, reqNbr c v = true → ¬ K c v)
    (hXsrc : ∀ v, K c v → SrcEdge c v → Src v ∧ own v = c)
    (hS : ∀ u v, Src u → own u = c → K u v → (Src v ∧ own v = c) ∨ v = c)
    (hKC : ∀ v, K (baseOf c) v → UpEdge (baseOf c) v)
    (huniq : ∀ v v', K (baseOf c) v → K (baseOf c) v' → v' = v)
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
  obtain ⟨hnsrc, _, hy, hdesc⟩ := lemma43_rev K hsymK c (baseOf c) y Src own
    (fun v => isHelper (guardOf c) v = true) (fun v => stopB v = true) hX hS
    (hC2_of_D4 K c hc hKC huniq) hH
    (fun v hv h => by rw [hnS v hv] at h; exact Bool.false_ne_true h)
    (by rw [hbase]; exact Bool.false_ne_true) hpar
    (fun w hw h => by rw [hfree w hw] at h; exact Bool.false_ne_true h) hreach
  refine ⟨?_, hdesc⟩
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

end ConvexUnfolding.SectionI.Fib.L43R
