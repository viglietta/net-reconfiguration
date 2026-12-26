module

public import ConvexUnfolding.Nets.PropW.X2Reduce
public import ConvexUnfolding.Nets.Exterior.AsmRelabel

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A linear-time certificate for Python `tree_parts` (`UnionFind.ufTreeParts`), generic part

Module `ConvexUnfolding.Nets.PropW.TreeCert`, namespace `ConvexUnfolding.SectionI.PropW.TreeCert`.

EXT's `ufTreeParts n Vl es` (Python `tree_parts`) is cubic when evaluated by the kernel
(quick-find renaming plus `minima`). This module replaces the evaluation by a certificate that a
kernel `decide` checks with two-level (64-block) lookups only:

* a labelling `L` (component minima) that is constant on every pair, with `L q ≤ q`;
* a reach certificate per face (`certQ`): parent `P q`, index `I q` of the pair joining `q` to its
  parent, depth `D (P q) < D q`, same label;
* the forest count `#pairs + #roots = n`.

Proved here (only the displayed hypotheses):

* `uf_cert`: such a certificate computes `ufTreeParts n (range n) es` exactly: the parts are the
  label classes of the roots, in increasing order of roots;
* `uf_unord_nodup`: if `ufRun` succeeds, no pair is a loop and no two pairs join the same two
  faces (as unordered pairs);
* `part_reach`: inside one Python part, any two faces are joined by a path of pairs that never leaves
  the part (transported to any relation `T` containing the pairs inside the part);
* `part_shape`: every part is `Vl.filter (same block as r)` for some `r ∈ Vl`;
* `flatten_getD'`: 64-block lookup `lk2` equals lookup in the flattened list.

Nothing about the canonical mask is proved here (see `ConvexUnfolding.Nets.PropW.LocalComb`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.PropW.TreeCert

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode (Adj adj_symm)
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (iteT iteF)

/-! ### Blocks -/

/-- Two-level lookup in 64-blocks. -/
def lk2 {α : Type} (c : List (List α)) (d : α) (i : Nat) : α := (c.getD (i/64) []).getD (i%64) d

/-- Blocks of length 64, the last one of length at most 64. -/
def shape64 {α : Type} : List (List α) → Bool
  | [] => true
  | [a] => decide (a.length≤64)
  | a::b::rest => a.length==64 && shape64 (b::rest)

theorem getD_app_left {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (h : i<l1.length) :
    (l1++l2).getD i d=l1.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (h : l1.length≤i) :
    (l1++l2).getD i d=l2.getD (i-l1.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem flatten_getD' {α : Type} : ∀ (c : List (List α)), shape64 c=true → ∀ (d : α) (i : Nat),
    c.flatten.getD i d=lk2 c d i
  | [], _, d, i => by simp [lk2]
  | [a], h, d, i => by
    simp only [shape64, decide_eq_true_eq] at h
    simp only [lk2, List.flatten_cons, List.flatten_nil, List.append_nil]
    by_cases hi : i<64
    · rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      have : i/64≠0 := by omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero this
      rw [hj]; simp
  | a::b::rest, h, d, i => by
    simp only [shape64, Bool.and_eq_true, beq_iff_eq] at h
    have ih := flatten_getD' (b::rest) h.2 d (i-64)
    simp only [lk2] at ih ⊢
    rw [List.flatten_cons]
    by_cases hi : i<64
    · rw [getD_app_left _ _ _ _ (by omega), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; rfl
    · rw [getD_app_right _ _ _ _ (by omega), h.1, ih,
        show i/64=(i-64)/64+1 by omega, show i%64=(i-64)%64 by omega, List.getD_cons_succ]

theorem getD_mem_lt {α : Type} (l : List α) (i : Nat) (d : α) (h : i<l.length) : l.getD i d∈l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem _

/-! ### Reach certificates -/

/-- Reach certificate at one face (`l`, `p`, `ix`, `dp`: labels, parents, pair indices, depths;
`ea` pair lookup; `m` the number of pairs). -/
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

/-- A labelling constant on every pair is constant along paths. -/
theorem label_of_reach (es : List (Nat × Nat)) (L : Nat → Nat) (hst : ∀ p, p∈es → L p.1=L p.2)
    {u v : Nat} (h : Reach (Adj es) u v) : L u=L v :=
  reach_label L (fun a b hab => by
    rcases hab with h1|h1
    · exact hst _ h1
    · exact (hst _ h1).symm) h

/-! ### The certificate computes `ufTreeParts` -/

theorem J_final (n : Nat) (es : List (Nat × Nat)) (hlt : ∀ p, p∈es → p.1<n ∧ p.2<n) :
    J n (qfRun (List.range n) es).1 es := by
  have hJ := qf_inv n es [] (List.range n) hlt (J_init n)
  simpa using hJ

/-- **The certificate computes Python `tree_parts`.** -/
theorem uf_cert (n : Nat) (es : List (Nat × Nat)) (L P I D : Nat → Nat) (ea : Nat → Nat × Nat) (m : Nat)
    (hes : ∀ p, p∈es → p.1<n ∧ p.2<n ∧ L p.1=L p.2)
    (hea : ∀ i, i<m → ea i∈es)
    (hc : ∀ q, q<n → certQ L P I D ea m q=true)
    (hcnt : es.length+((List.range n).filter (fun q => L q==q)).length=n) :
    ufTreeParts n (List.range n) es=some (((List.range n).filter (fun q => L q==q)).map
      (fun r => (List.range n).filter (fun g => L g==r))) := by
  have hlt : ∀ p, p∈es → p.1<n ∧ p.2<n := fun p hp => ⟨(hes p hp).1, (hes p hp).2.1⟩
  have hst : ∀ p, p∈es → L p.1=L p.2 := fun p hp => (hes p hp).2.2
  have hreach : ∀ q, q<n → Reach (Adj es) q (L q) :=
    fun q hq => reach_of_certQ es n m hlt L P I D ea hea hc _ q hq (Nat.lt_succ_self _)
  have hle : ∀ q, q<n → L q≤q := by
    intro q hq
    have h := hc q hq
    unfold certQ at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have hLL : ∀ q, q<n → L (L q)=L q := fun q hq => (label_of_reach es L hst (hreach q hq)).symm
  have hiff : ∀ u v, u<n → v<n → (Reach (Adj es) u v ↔ L u=L v) := by
    intro u v hu hv
    refine ⟨label_of_reach es L hst, fun he => ?_⟩
    have h2 := reach_symm (adj_symm es) (hreach v hv)
    rw [← he] at h2
    exact reach_trans (hreach u hu) h2
  have hJ := J_final n es hlt
  generalize hrep : (qfRun (List.range n) es).1=rep at hJ
  have hc' : ∀ u v, u∈List.range n → v∈List.range n → (ufFind rep u=ufFind rep v ↔ L u=L v) := by
    intro u v hu hv
    have hu' := List.mem_range.mp hu
    have hv' := List.mem_range.mp hv
    rw [hJ.2 u v hu' hv', hiff u v hu' hv']
  have hmin : minima (ufFind rep) (List.range n)=(List.range n).filter (fun q => L q==q) := by
    rw [minima_congr (ufFind rep) L (List.range n) hc']
    unfold minima
    apply List.filter_congr
    intro f hf
    have hf' := List.mem_range.mp hf
    apply Bool.eq_iff_iff.mpr
    rw [isMin_iff]
    simp only [beq_iff_eq]
    constructor
    · intro H
      apply Classical.byContradiction
      intro hne
      have := hle f hf'
      exact H (L f) (List.mem_range.mpr (by omega)) (by omega) (hLL f hf')
    · intro he g hg hgf hL
      have := hle g (List.mem_range.mp hg)
      omega
  have hVl : ∀ v, v∈List.range n → v<n := fun v hv => List.mem_range.mp hv
  have hesV : ∀ p, p∈es → p.1∈List.range n ∧ p.2∈List.range n :=
    fun p hp => ⟨List.mem_range.mpr (hlt p hp).1, List.mem_range.mpr (hlt p hp).2⟩
  have hcount := qf_count n (List.range n) List.nodup_range hVl es [] (List.range n) hesV (J_init n)
  rw [minima_range n _ hVl, hrep, hmin, List.length_range] at hcount
  have h0 : (qfRun (List.range n) es).2=0 := by omega
  unfold ufTreeParts
  rw [uf_qf, iteT h0, hrep, Option.map_some]
  apply congrArg some
  unfold ufGroups
  rw [hmin]
  apply List.map_congr_left
  intro r hr
  obtain ⟨hrn, hrr⟩ := List.mem_filter.mp hr
  simp only [beq_iff_eq] at hrr
  apply List.filter_congr
  intro g hg
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  rw [hc' g r hg hrn, hrr]

/-! ### Python `tree_parts` success: no loops, no repeated hinges -/

/-- Unordered pair. -/
def unord (p : Nat × Nat) : Nat × Nat := (min p.1 p.2, max p.1 p.2)

theorem unord_eq_iff (p q : Nat × Nat) :
    unord p=unord q ↔ (p.1=q.1 ∧ p.2=q.2) ∨ (p.1=q.2 ∧ p.2=q.1) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [unord, Prod.mk.injEq, Nat.min_def, Nat.max_def]
  constructor
  · intro h; split at h <;> split at h <;> omega
  · intro h; split <;> split <;> omega

theorem ufJoin_some_ne {rep : List Nat} {p : Nat × Nat} {r : List Nat} (h : ufJoin rep p=some r) :
    ufFind rep p.1≠ufFind rep p.2 := by
  unfold ufJoin at h
  split at h
  · simp at h
  · assumption

theorem uf_unord_gen (n : Nat) : ∀ (es d : List (Nat × Nat)) (rep r : List Nat),
    (∀ p, p∈es → p.1<n ∧ p.2<n) → (∀ p, p∈d → p.1<n ∧ p.2<n) → J n rep d → ufRun rep es=some r →
    (es.map unord).Nodup ∧ (∀ p, p∈es → p.1≠p.2) ∧ (∀ p, p∈es → ∀ q, q∈d → unord p≠unord q)
  | [], _, _, _, _, _, _, _ => by simp
  | p::ps, d, rep, r, hes, hd, hJ, hr => by
    have hp := hes p (by simp)
    cases hj : ufJoin rep p with
    | none => rw [ufRun_none ps hj] at hr; simp at hr
    | some r' =>
      rw [ufRun_some ps hj] at hr
      have hne := ufJoin_some_ne hj
      have hJ' := J_join n rep d p r' hJ hp.1 hp.2 hj
      have hd' : ∀ q, q∈d++[p] → q.1<n ∧ q.2<n := by
        intro q hq
        rcases List.mem_append.mp hq with h|h
        · exact hd q h
        · rw [List.mem_singleton.mp h]; exact hp
      obtain ⟨ih1, ih2, ih3⟩ := uf_unord_gen n ps (d++[p]) r' r (fun q hq => hes q (by simp [hq])) hd' hJ' hr
      have hpd : ∀ q, q∈d → unord p≠unord q := by
        intro q hq he
        have hq' := hd q hq
        have hrq : Reach (Adj d) q.1 q.2 := reach_single (Or.inl hq)
        have hf := (hJ.2 q.1 q.2 hq'.1 hq'.2).mpr hrq
        rcases (unord_eq_iff p q).mp he with ⟨h1, h2⟩|⟨h1, h2⟩
        · exact hne (by rw [h1, h2]; exact hf)
        · exact hne (by rw [h1, h2]; exact hf.symm)
      refine ⟨?_, ?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih1⟩
        obtain ⟨p', hp', he⟩ := List.mem_map.mp hm
        exact ih3 p' hp' p (by simp) he
      · intro q hq
        rcases List.mem_cons.mp hq with h|h
        · subst h; intro he; exact hne (by rw [he])
        · exact ih2 q h
      · intro q hq q' hq'
        rcases List.mem_cons.mp hq with h|h
        · subst h; exact hpd q' hq'
        · exact ih3 q h q' (by simp [hq'])

/-- **On success, no loop and no repeated hinge.** -/
theorem uf_unord_nodup (n : Nat) (es : List (Nat × Nat)) (hes : ∀ p, p∈es → p.1<n ∧ p.2<n)
    (rep : List Nat) (h : ufRun (List.range n) es=some rep) :
    (es.map unord).Nodup ∧ ∀ p, p∈es → p.1≠p.2 := by
  obtain ⟨h1, h2, _⟩ := uf_unord_gen n es [] (List.range n) rep hes (by simp) (J_init n) h
  exact ⟨h1, h2⟩

/-! ### Parts -/

theorem part_shape (Vl rep part : List Nat) (h : part∈ufGroups Vl rep) :
    ∃ r, r∈Vl ∧ part=Vl.filter (fun g => ufFind rep g==ufFind rep r) := by
  unfold ufGroups at h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  exact ⟨r, (List.mem_filter.mp hr).1, rfl⟩

theorem uf_some_J (n : Nat) (Vl : List Nat) (es : List (Nat × Nat)) (hes : ∀ p, p∈es → p.1<n ∧ p.2<n)
    (parts : List (List Nat)) (h : ufTreeParts n Vl es=some parts) :
    ∃ rep, ufRun (List.range n) es=some rep ∧ J n rep es ∧ parts=ufGroups Vl rep := by
  unfold ufTreeParts at h
  cases hr : ufRun (List.range n) es with
  | none => rw [hr] at h; simp at h
  | some rep =>
    rw [hr, Option.map_some, Option.some.injEq] at h
    exact ⟨rep, rfl, uf_some_inv n es hes rep hr, h.symm⟩

/-- **Paths inside one part.** Any relation `T` that contains the pairs inside a part connects
any two faces of the part. -/
theorem part_reach (n : Nat) (Vl : List Nat) (es : List (Nat × Nat)) (rep : List Nat)
    (hJ : J n rep es) (hVl : ∀ v, v∈Vl → v<n) (hesV : ∀ p, p∈es → p.1∈Vl ∧ p.2∈Vl)
    (part : List Nat) (hpart : part∈ufGroups Vl rep) (T : Nat → Nat → Prop)
    (hT : ∀ a b, a∈part → b∈part → Adj es a b → T a b) :
    ∀ u v, u∈part → v∈part → Reach T u v := by
  obtain ⟨r, hrV, rfl⟩ := part_shape Vl rep part hpart
  intro u v hu hv
  have hu' := List.mem_filter.mp hu
  have hv' := List.mem_filter.mp hv
  simp only [beq_iff_eq] at hu' hv'
  have huv : Reach (Adj es) u v :=
    (hJ.2 u v (hVl u hu'.1) (hVl v hv'.1)).mp (hu'.2.trans hv'.2.symm)
  have key : ∀ w, Reach (Adj es) u w →
      w∈Vl.filter (fun g => ufFind rep g==ufFind rep r) ∧ Reach T u w := by
    intro w hw
    induction hw with
    | refl => exact ⟨hu, .refl⟩
    | @step i j _ hij ih =>
      obtain ⟨hi, hTi⟩ := ih
      have hjV : j∈Vl := by
        rcases hij with h|h
        · exact (hesV _ h).2
        · exact (hesV _ h).1
      have hiV := (List.mem_filter.mp hi).1
      have hfij : ufFind rep i=ufFind rep j :=
        (hJ.2 i j (hVl i hiV) (hVl j hjV)).mpr (reach_single hij)
      have hj : j∈Vl.filter (fun g => ufFind rep g==ufFind rep r) := by
        refine List.mem_filter.mpr ⟨hjV, ?_⟩
        have := (List.mem_filter.mp hi).2
        simp only [beq_iff_eq] at this ⊢
        rw [← hfij]; exact this
      exact ⟨hj, .step hTi (hT i j hi hj hij)⟩
  exact (key v huv).2

end ConvexUnfolding.SectionI.PropW.TreeCert
