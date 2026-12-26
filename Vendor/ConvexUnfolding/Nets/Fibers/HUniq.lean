module

public import ConvexUnfolding.Nets.Fibers.DescMask

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# `huniq`: at most one cut spoke at a baseline vertex (D4 of `decode`)

Proved (every `N`, every mask `m`, `c ∈ {0,1,2}`):
* `selOK_all`, `cntOK_all` (`decide +kernel` over the 2,697 exterior labels and the 1,797 source-free
  faces, chunked lookups): a non-port label whose two certificate faces lie in the baseline disk of
  row `(c, C_c)` has `C_c` as an endpoint; the baseline disk has 3 faces; exactly 3 labels have `C_c`
  as an endpoint;
* `tp_one`: `treeParts n V es = some 1` and `#V = 3` give `es.length = 2`;
* `cut_spoke`: a cut label `{C_c, v}` of `Kmask N m` is an exterior label `x` with endpoint `C_c` and
  exterior bit `0`;
* `huniq_of_decode`: if the exterior part of `m` passes `ExteriorDecode.decode N` (the interface's
  `DecodedSpec`), then `Kmask N m (baseOf c) v → Kmask N m (baseOf c) v' → v' = v` (the hypothesis
  `huniq` of `DM.desc_mask` / `L43R.lemma43_mesh_rev`);
* `desc_mask_dec`: `DM.desc_mask` with `huniq` discharged.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.HU

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionI.Fib.G4 ConvexUnfolding.SectionI.Fib.L43 ConvexUnfolding.SectionI.Fib.MC

/-! ### Data -/

def hitF (f : Nat × Nat × Nat) (v : Nat) : Bool := f.1 == v || f.2.1 == v || f.2.2 == v

/-- `inBaseline` with chunked face lookups. -/
def inBL (b : Nat × Nat) (q : Nat) : Bool := decide (q < 561) && hitF (lk 64 CF (0,0,0) q) b.2

/-- The exterior label `x` has endpoint `C`. -/
def touchesB (C x : Nat) : Bool := (lk 64 CE (0,0) x).1 == C || (lk 64 CE (0,0) x).2 == C

def selOK (b : Nat × Nat) : Bool :=
  (List.range 2697).all (fun x =>
    !(!isPortB (lk 64 CE (0,0) x) && inBL b (lk 64 CI (0,0) x).1 && inBL b (lk 64 CI (0,0) x).2) ||
      touchesB b.2 x)

def cntOK (b : Nat × Nat) : Bool :=
  ((List.range 1797).countP (inBL b) == 3) && (((List.range 2697).filter (touchesB b.2)).length == 3)

theorem selOK_all : selOK (0,78) = true ∧ selOK (1,79) = true ∧ selOK (2,148) = true := by
  decide +kernel

theorem cntOK_all : cntOK (0,78) = true ∧ cntOK (1,79) = true ∧ cntOK (2,148) = true := by
  decide +kernel

theorem inBaseline_eq (b : Nat × Nat) (q : Nat) : inBaseline b q = inBL b q := by
  unfold inBaseline inBL hitF; rw [lkF]

theorem rows_of (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    baselineRows.getD c (0,0) ∈ baselineRows ∧
    (baselineRows.getD c (0,0) = (0,78) ∨ baselineRows.getD c (0,0) = (1,79) ∨
      baselineRows.getD c (0,0) = (2,148)) := by
  rw [baselineRows_eq]; rcases hc with rfl | rfl | rfl <;> simp

/-! ### Generic list facts -/

theorem tp_one (V : Nat → Bool) (es : List (Nat × Nat)) (h : treeParts 1797 V es = some 1)
    (hc : (List.range 1797).countP V = 3) : es.length = 2 := by
  unfold treeParts at h
  simp only at h
  split at h
  · next hc' =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc'
    have := Option.some.inj h
    omega
  · simp at h

theorem len_le_one (f : Nat → Option (Nat × Nat)) (n t : Nat)
    (h : ∀ x, x < n → (f x).isSome = true → x = t) : ((List.range n).filterMap f).length ≤ 1 := by
  rw [List.length_filterMap_eq_countP]
  calc _ ≤ (List.range n).countP (fun x => x == t) :=
        List.countP_mono_left (fun x hx hs => by rw [h x (List.mem_range.mp hx) hs]; simp)
    _ = (List.range n).count t := List.count_eq_countP.symm
    _ ≤ 1 := by rw [List.nodup_range.count]; split <;> omega

theorem third (l : List Nat) (hl : l.length = 3) (hn : l.Nodup) (a b : Nat) (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : ∃ t, ∀ x ∈ l, x ≠ a → x ≠ b → x = t := by
  match l, hl with
  | [s1, s2, s3], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    refine ⟨if s1 ≠ a ∧ s1 ≠ b then s1 else if s2 ≠ a ∧ s2 ≠ b then s2 else s3, ?_⟩
    intro x hx hxa hxb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    split
    · omega
    · split <;> omega

/-! ### Cut spokes -/

/-- A cut label `{C, v}` at a baseline vertex is an exterior label with endpoint `C` and bit `0`. -/
theorem cut_spoke (N : Nat) (m : List Bool) (C v : Nat) (hC3 : 3 ≤ C) (hC : C < 285)
    (hK : Kmask N m C v) :
    ∃ x, x < 2697 ∧ touchesB C x = true ∧ bit (extPart 2697 (extPos N) m) x = false ∧
      shiftPair N (E0 x) = (min C v, max C v) := by
  obtain ⟨p, hp, hl, hb⟩ := hK
  have hmem : (min C v, max C v) ∈ extEdges N ++ srcEdges N := by
    rw [← hl, MC.getD_lt _ _ hp]
    exact (fullLabels_perm N).mem_iff.mp (List.getElem_mem hp)
  rcases List.mem_append.mp hmem with h | h
  · unfold extEdges at h
    obtain ⟨d, hdm, hdd⟩ := List.mem_map.mp h
    have hlen : extEdgesLit.length = 2697 := lengths_ok.1
    have hx : extEdgesLit.idxOf d < 2697 := hlen ▸ List.idxOf_lt_length_of_mem hdm
    have hE : E0 (extEdgesLit.idxOf d) = d := by
      rw [E0_eq]
      rw [getD_lt _ (hlen ▸ hx), List.getElem_idxOf]
    refine ⟨extEdgesLit.idxOf d, hx, ?_, ?_, by rw [hE, hdd]⟩
    · have h1 := congrArg Prod.fst hdd
      have h2 := congrArg Prod.snd hdd
      unfold shiftPair at h1 h2
      simp only [] at h1 h2
      unfold touchesB
      rw [lkE, hE]
      rcases Nat.le_total C v with hcv | hcv
      · rw [Nat.min_eq_left hcv] at h1
        rw [(sh_eq_small hC).mp h1]; simp
      · rw [Nat.max_eq_left hcv] at h2
        rw [(sh_eq_small hC).mp h2]; simp
    · unfold extPart
      rw [bit_ofFn _ _ hx]
      simp only []
      have hpos : extPos N (extEdgesLit.idxOf d) = p := by
        unfold extPos
        rw [extEdges_getD N _ hx, hE, hdd, ← hl, MC.getD_lt _ _ hp]
        exact List.Nodup.idxOf_getElem (fullLabels_nodup N) p hp
      rw [hpos, hb]
  · exfalso
    unfold srcEdges at h
    obtain ⟨j, hj, he⟩ := List.mem_map.mp h
    obtain ⟨e1, e2⟩ := srcEdge_ends N j (List.mem_range.mp hj)
    rw [he] at e1 e2
    simp only [] at e1 e2
    unfold Src at e1 e2
    rcases Nat.le_total C v with hcv | hcv
    · rw [Nat.min_eq_left hcv] at e1; omega
    · rw [Nat.max_eq_left hcv] at e2; omega

/-- **`huniq` from `decode`** (D4 of the baseline disk at `C_c`). -/
theorem huniq_of_decode (N : Nat) (m : List Bool) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (hdec : ExteriorDecode.decode N (extPart 2697 (extPos N) m) = true) :
    ∀ v v', Kmask N m (baseOf c) v → Kmask N m (baseOf c) v' → v' = v := by
  intro v v' hv hv'
  apply Classical.byContradiction
  intro hne
  obtain ⟨hbm, hbv⟩ := rows_of c hc
  generalize hbdef : baselineRows.getD c (0,0) = b at hbm hbv
  have hbase : baseOf c = b.2 := by unfold baseOf; rw [hbdef]
  rw [hbase] at hv hv'
  have hC : 3 ≤ b.2 ∧ b.2 < 285 := by rcases hbv with rfl | rfl | rfl <;> decide
  have hsel : selOK b = true := by
    rcases hbv with rfl | rfl | rfl
    · exact selOK_all.1
    · exact selOK_all.2.1
    · exact selOK_all.2.2
  have hcnt : cntOK b = true := by
    rcases hbv with rfl | rfl | rfl
    · exact cntOK_all.1
    · exact cntOK_all.2.1
    · exact cntOK_all.2.2
  unfold cntOK at hcnt
  simp only [Bool.and_eq_true, beq_iff_eq] at hcnt
  obtain ⟨hcf, hct⟩ := hcnt
  -- D4
  have hD4 : treeParts 1797 (inBaseline b) (selEdges N (extPart 2697 (extPos N) m) (inBaseline b)) = some 1 := by
    unfold ExteriorDecode.decode at hdec
    simp only [Bool.and_eq_true] at hdec
    have := List.all_eq_true.mp hdec.1.1.1.1.1.1.2 b hbm
    simpa using this
  have h2 := tp_one _ _ hD4 (by
    rw [show (List.range 1797).countP (inBaseline b) = (List.range 1797).countP (inBL b) from
      List.countP_congr (fun q _ => by rw [inBaseline_eq])]
    exact hcf)
  -- the two cut spokes
  obtain ⟨x1, hx1, ht1, hb1, hs1⟩ := cut_spoke N m b.2 v hC.1 hC.2 hv
  obtain ⟨x2, hx2, ht2, hb2, hs2⟩ := cut_spoke N m b.2 v' hC.1 hC.2 hv'
  have hx12 : x1 ≠ x2 := by
    intro h; subst h
    rw [hs1] at hs2
    have e1 := congrArg Prod.fst hs2
    have e2 := congrArg Prod.snd hs2
    simp only [] at e1 e2
    apply hne
    rcases Nat.le_total b.2 v with h1 | h1 <;> rcases Nat.le_total b.2 v' with h2 | h2
    · rw [Nat.max_eq_right h1, Nat.max_eq_right h2] at e2; omega
    · rw [Nat.min_eq_left h1, Nat.min_eq_right h2] at e1
      rw [Nat.max_eq_right h1, Nat.max_eq_left h2] at e2; omega
    · rw [Nat.min_eq_right h1, Nat.min_eq_left h2] at e1
      rw [Nat.max_eq_left h1, Nat.max_eq_right h2] at e2; omega
    · rw [Nat.min_eq_right h1, Nat.min_eq_right h2] at e1; omega
  let s := (List.range 2697).filter (touchesB b.2)
  have hmemS : ∀ x, x < 2697 → touchesB b.2 x = true → x ∈ s := fun x hx ht =>
    List.mem_filter.mpr ⟨List.mem_range.mpr hx, ht⟩
  obtain ⟨t, ht⟩ := third s hct (List.nodup_range.filter _) x1 x2 (hmemS x1 hx1 ht1) (hmemS x2 hx2 ht2) hx12
  have hle : (selEdges N (extPart 2697 (extPos N) m) (inBaseline b)).length ≤ 1 := by
    unfold selEdges
    apply len_le_one _ _ t
    intro x hx hs
    split at hs
    · next hcond =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      obtain ⟨⟨⟨hbit, hpi⟩, hf1⟩, hf2⟩ := hcond
      have hnp := nonport_of_ne N x hx (isPortIdx_false N hpi)
      rw [locEnds_nonport N x hx hnp, inBaseline_eq] at hf1 hf2
      have hall := List.all_eq_true.mp hsel x (List.mem_range.mpr hx)
      rw [lkE, lkI] at hall
      simp only [hnp, hf1, hf2, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_or] at hall
      apply ht x (hmemS x hx hall)
      · intro h; subst h; rw [hb1] at hbit; exact Bool.false_ne_true hbit
      · intro h; subst h; rw [hb2] at hbit; exact Bool.false_ne_true hbit
    · simp at hs
  omega

/-- **Lemma 4.3 for a decoded mask**, `huniq` discharged. -/
theorem desc_mask_dec (N : Nat) (m : List Bool) (o : List Nat) (c y : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (h3 : ThreeRootCut N (srcPart (3*N) (srcPos N) m)) (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o)
    (hdec : ExteriorDecode.decode N (extPart 2697 (extPos N) m) = true)
    (hpar : Kmask N m c y) (hfree : ∀ w, Desc (Kmask N m) c y w → stopB w = false)
    (hreach : ∃ r, stopB r = true ∧ Reach (Kmask N m) c r) :
    y ∈ candidates c ∧
    ∀ w, Desc (Kmask N m) c y w →
      w = c ∨ (Src N w ∧ ownM o w = c) ∨ w = baseOf c ∨ isHelper (guardOf c) w = true :=
  DM.desc_mask N m o c y hc h3 ho hdec (huniq_of_decode N m c hc hdec) hpar hfree hreach

end ConvexUnfolding.SectionI.Fib.HU
