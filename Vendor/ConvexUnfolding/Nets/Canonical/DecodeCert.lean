module

public import ConvexUnfolding.Nets.Canonical.Canonical
public import ConvexUnfolding.Nets.Canonical.BodyLayout
public import ConvexUnfolding.Nets.Exterior.LabelStable
public import ConvexUnfolding.Nets.Exterior.PyBlueprintData
public import ConvexUnfolding.Nets.Exterior.ExteriorDecode

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Certificates for the `treeParts` calls of `decode` (generic part)

The `decode` computes `labels 1797 es` by 1797 relaxation sweeps, far beyond kernel
reach on the canonical exterior. This module replaces each such call by a literal labelling `L`
(given in 64-blocks `Lc`, `L = Lc.flatten`), justified by a Boolean certificate check
`certAll` that uses only two-level lookups (`ExteriorMesh.lk 64`):

* stability on every selected pair, `L q ≤ q`, and a parent/depth reach certificate
  (`P`, `I`, `D`: parent face, index of the joining pair, depth strictly decreasing to a root);
* the forest count of `treeParts` (`#pairs + #roots = #V`) and the number of roots.

Proved here (no hypotheses beyond those displayed):

* `flatten_getD`: block lookup equals lookup in the flattened list (`shapeOK` blocks);
* `labels_eq_of`: a stable labelling with `L q ≤ q` that every face reaches is `labels n es`
  (uses EXT's `labels_stable`, `labels_le`, `labels_lt` from `ConvexUnfolding.Nets.Exterior.LabelStable` and the `labels_inv`);
* `tp_cert`: `certAll … = true → labels 1797 E = L ∧ treeParts 1797 V E = some k`;
* `roots_fast`;
* `sel_eq`: `selEdges 1 e0 V = selFast V` (the selection with `testBit` on `e0Mask` and block
  lookups `CE`, `CI`), and `inGuard_fast`, `inBaseline_fast` (block lookups `CF`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.CanB

open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.LabelStable (labels_stable labels_le labels_lt sweeps_length)

/-! ### Blocks -/

/-- Blocks of length 64, the last one of length at most 64. -/
def shapeOK {α : Type} : List (List α) → Bool
  | [] => true
  | [a] => decide (a.length≤64)
  | a::b::rest => a.length==64 && shapeOK (b::rest)

theorem flatten_getD {α : Type} : ∀ (c : List (List α)), shapeOK c=true → ∀ (d : α) (i : Nat),
    c.flatten.getD i d=lk 64 c d i
  | [], _, d, i => by simp [lk]
  | [a], h, d, i => by
    simp only [shapeOK, decide_eq_true_eq] at h
    unfold lk
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    by_cases hi : i<64
    · rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      have : i/64≠0 := by omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero this
      rw [hj]; simp
  | a::b::rest, h, d, i => by
    simp only [shapeOK, Bool.and_eq_true, beq_iff_eq] at h
    have ih := flatten_getD (b::rest) h.2 d (i-64)
    unfold lk at ih ⊢
    rw [List.flatten_cons]
    by_cases hi : i<64
    · rw [getD_append_left' _ _ _ _ (by omega), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; rfl
    · rw [getD_append_right' _ _ _ _ (by omega), h.1, ih,
        show i/64=(i-64)/64+1 by omega, show i%64=(i-64)%64 by omega, List.getD_cons_succ]

theorem getD_mem' {α : Type} (l : List α) (i : Nat) (d : α) (h : i<l.length) : l.getD i d∈l := by
  rw [getD_lt _ h]; exact List.getElem_mem _

/-! ### Labels from a certificate -/

/-- **Uniqueness of the stable labelling.** -/
theorem labels_eq_of (n : Nat) (es : List (Nat × Nat)) (hes : ∀ p, p∈es → p.1<n ∧ p.2<n)
    (L : List Nat) (hlen : L.length=n) (hst : stableB es L=true) (hle : ∀ q, q<n → labAt L q≤q)
    (hr : ∀ q, q<n → Reach (Adj es) q (labAt L q)) : labels n es=L := by
  have hM := labels_stable n es hes
  have hinv := labels_inv n es
  have hMl : (labels n es).length=n := by unfold labels; rw [sweeps_length]; simp
  have key : ∀ q, q<n → labAt (labels n es) q=labAt L q := by
    intro q hq
    have h1 : labAt (labels n es) q≤labAt L q := by
      rw [stable_reach hM (hr q hq)]; exact labels_le n es _
    have h2 : labAt L q≤labAt (labels n es) q := by
      rw [stable_reach hst (hinv q)]; exact hle _ (labels_lt n es q hq)
    omega
  apply List.ext_getElem (by rw [hMl, hlen])
  intro i h1 h2
  have := key i (by omega)
  unfold labAt at this
  rwa [getD_lt _ h1, getD_lt _ h2] at this

/-- Reach certificate at one face (`l`, `p`, `ix`, `dp`, `ea`: labels, parents, pair indices,
depths, pair lookup; `m` the number of pairs). -/
def certQ (l p ix dp : Nat → Nat) (ea : Nat → Nat × Nat) (m q : Nat) : Bool :=
  decide (l q≤q) && (l q==q || (decide (ix q<m) && decide (dp (p q)<dp q) && l (p q)==l q &&
    (ea (ix q)==(q,p q) || ea (ix q)==(p q,q))))

theorem reach_of_certQ (es : List (Nat × Nat)) (n m : Nat) (hes : ∀ p, p∈es → p.1<n ∧ p.2<n)
    (l p ix dp : Nat → Nat) (ea : Nat → Nat × Nat) (hea : ∀ i, i<m → ea i∈es)
    (hc : ∀ q, q<n → certQ l p ix dp ea m q=true) :
    ∀ d q, q<n → dp q<d → Reach (Adj es) q (l q) := by
  intro d
  induction d with
  | zero => intro q _ h; omega
  | succ d ih =>
    intro q hq hd
    have h := hc q hq
    unfold certQ at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h.2 with h0|⟨⟨⟨hix,hdp⟩,hl⟩,he⟩
    · rw [h0]; exact .refl
    · have hm := hea _ hix
      have hadj : Adj es q (p q) := by
        rcases he with he|he
        · exact Or.inl (he ▸ hm)
        · exact Or.inr (he ▸ hm)
      have hpn : p q<n := by
        rcases he with he|he
        · have := (hes _ hm).2; rw [he] at this; exact this
        · have := (hes _ hm).1; rw [he] at this; exact this
      have := ih (p q) hpn (by omega)
      rw [hl] at this
      exact reach_trans (reach_single hadj) this

/-- The full Boolean certificate for one `treeParts 1797 V E` call. -/
def certAll (V : Nat → Bool) (Ec : List (List (Nat × Nat))) (Lc Pc Ic Dc : List (List Nat)) (m k : Nat) :
    Bool :=
  shapeOK Ec && shapeOK Lc && Lc.flatten.length==1797 && Ec.flatten.length==m &&
  Ec.flatten.all (fun e => decide (e.1<1797) && decide (e.2<1797) && lk 64 Lc 0 e.1==lk 64 Lc 0 e.2) &&
  (List.range 1797).all (certQ (lk 64 Lc 0) (lk 64 Pc 0) (lk 64 Ic 0) (lk 64 Dc 0) (lk 64 Ec (0,0)) m) &&
  m+((List.range 1797).filter (fun q => V q && lk 64 Lc 0 q==q)).length==(List.range 1797).countP V &&
  ((List.range 1797).filter (fun q => V q && lk 64 Lc 0 q==q)).length==k

theorem labAt_flatten (Lc : List (List Nat)) (hs : shapeOK Lc=true) (hl : Lc.flatten.length=1797)
    (q : Nat) (hq : q<1797) : labAt Lc.flatten q=lk 64 Lc 0 q := by
  unfold labAt
  rw [← flatten_getD Lc hs 0 q, getD_lt _ (by omega), getD_lt _ (by omega)]

theorem roots_fast (V : Nat → Bool) (Lc : List (List Nat)) (hs : shapeOK Lc=true)
    (hl : Lc.flatten.length=1797) :
    roots 1797 V Lc.flatten=(List.range 1797).filter (fun q => V q && lk 64 Lc 0 q==q) := by
  unfold roots
  apply List.filter_congr
  intro q hq
  rw [labAt_flatten Lc hs hl q (List.mem_range.mp hq)]

/-- **A checked certificate computes `labels` and `treeParts`.** -/
theorem tp_cert (V : Nat → Bool) (Ec : List (List (Nat × Nat))) (Lc Pc Ic Dc : List (List Nat)) (m k : Nat)
    (h : certAll V Ec Lc Pc Ic Dc m k=true) :
    labels 1797 Ec.flatten=Lc.flatten ∧ treeParts 1797 V Ec.flatten=some k := by
  unfold certAll at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hsE,hsL⟩,hlL⟩,hm⟩,hE⟩,hQ⟩,hcnt⟩,hk⟩ := h
  have hes : ∀ p, p∈Ec.flatten → p.1<1797 ∧ p.2<1797 := by
    intro p hp
    have := List.all_eq_true.mp hE p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2⟩
  have hst : stableB Ec.flatten Lc.flatten=true := by
    unfold stableB
    apply List.all_eq_true.mpr
    intro p hp
    have := List.all_eq_true.mp hE p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [labAt_flatten Lc hsL hlL _ this.1.1, labAt_flatten Lc hsL hlL _ this.1.2]
    exact this.2
  have hc : ∀ q, q<1797 → certQ (lk 64 Lc 0) (lk 64 Pc 0) (lk 64 Ic 0) (lk 64 Dc 0) (lk 64 Ec (0,0)) m q=true :=
    fun q hq => List.all_eq_true.mp hQ q (List.mem_range.mpr hq)
  have hea : ∀ i, i<m → lk 64 Ec (0,0) i∈Ec.flatten := by
    intro i hi
    rw [← flatten_getD Ec hsE]
    exact getD_mem' _ _ _ (by omega)
  have hlab : labels 1797 Ec.flatten=Lc.flatten := by
    apply labels_eq_of 1797 _ hes _ hlL hst
    · intro q hq
      have := hc q hq
      unfold certQ at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      rw [labAt_flatten Lc hsL hlL q hq]; exact this.1
    · intro q hq
      rw [labAt_flatten Lc hsL hlL q hq]
      exact reach_of_certQ Ec.flatten 1797 m hes _ _ _ _ _ hea hc _ q hq (Nat.lt_succ_self _)
  refine ⟨hlab, ?_⟩
  unfold treeParts
  simp only
  rw [hlab, hst, roots_fast V Lc hsL hlL, hm, hcnt, hk]
  simp

/-! ### Fast selections -/

def inGuardF (g : SectionC.FixedGuardData.GuardSpec) (q : Nat) : Bool :=
  decide (q<1797) && guardVerts g (lk 64 CF (0,0,0) q).1 && guardVerts g (lk 64 CF (0,0,0) q).2.1 &&
    guardVerts g (lk 64 CF (0,0,0) q).2.2

theorem inGuard_fast (g : SectionC.FixedGuardData.GuardSpec) : inGuard g=inGuardF g := by
  funext q; simp only [inGuard, inGuardF, lkF]

def inBaselineF (b : Nat × Nat) (q : Nat) : Bool :=
  decide (q<561) && ((lk 64 CF (0,0,0) q).1==b.2 || (lk 64 CF (0,0,0) q).2.1==b.2 ||
    (lk 64 CF (0,0,0) q).2.2==b.2)

theorem inBaseline_fast (b : Nat × Nat) : inBaseline b=inBaselineF b := by
  funext q; simp only [inBaseline, inBaselineF, lkF]

/-- `selEdges 1 e0 V` with `testBit` and block lookups. -/
def selFast (V : Nat → Bool) : List (Nat × Nat) :=
  (List.range 2697).filterMap (fun x =>
    if e0Mask.testBit x && !isPortB (lk 64 CE (0,0) x) && V (lk 64 CI (0,0) x).1 && V (lk 64 CI (0,0) x).2
    then some (lk 64 CI (0,0) x) else none)

theorem filterMap_congr_mem {α β : Type} (f g : α → Option β) : ∀ (l : List α),
    (∀ x, x∈l → f x=g x) → l.filterMap f=l.filterMap g
  | [], _ => rfl
  | a::l, h => by
    simp only [List.filterMap_cons]
    rw [h a (List.mem_cons_self), filterMap_congr_mem f g l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem bit_e0 (x : Nat) (hx : x<2697) : bit e0 x=e0Mask.testBit x := by
  unfold bit e0
  rw [getD_lt _ (by simp; exact hx)]
  simp

theorem isPortIdx_one' (x : Nat) (hx : x<2697) : isPortIdx 1 x=isPortB (E0 x) := by
  cases h : isPortIdx 1 x
  · exact (nonport_of_ne 1 x hx (isPortIdx_false 1 h)).symm
  · unfold isPortIdx at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have hc : ∃ c, c<3 ∧ x=port 1 c := by
      rcases h with (h|h)|h
      · exact ⟨0, by decide, h⟩
      · exact ⟨1, by decide, h⟩
      · exact ⟨2, by decide, h⟩
    obtain ⟨c, hc, rfl⟩ := hc
    rw [port_eq 1 c hc, (E0_port c hc).1]
    unfold portEdge; split <;> (try split) <;> rfl

/-- **The selections of `decode` at `e0`, in fast form.** -/
theorem sel_eq (V : Nat → Bool) : selEdges 1 e0 V=selFast V := by
  unfold selEdges selFast
  apply filterMap_congr_mem
  intro x hx
  have hx' := List.mem_range.mp hx
  rw [bit_e0 x hx', isPortIdx_one' x hx', lkE, lkI]
  cases hp : isPortB (E0 x)
  · rw [locEnds_nonport (N:=1) x hx' hp]
  · simp

end ConvexUnfolding.SectionI.CanB
