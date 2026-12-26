module

public import ConvexUnfolding.Nets.Exterior.LabelStable

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Python `tree_parts` (union-find) versus the forest test

`ufTreeParts n Vl es` is the Lean model. The DSU state is represented by the partition it
encodes: `rep[v]` names the block of `v` (`ufFind`), `ufJoin` fails iff both ends name the same
block (Python `join` returns `False` iff `find a == find b`) and otherwise renames one block to
the other. The vertex list `Vl` and the pair list `es`
are the already-filtered inputs (Python skips selected hinges that do not have both faces in
`vertices`; the callers in `DecodePython` perform that filter).

Proved here, for every `n`, every vertex predicate `V` and every pair list `es` whose pairs
have both ends `< n` and in `V` (with `Vl = (List.range n).filter V`):

* `treeParts_eq_uf`: `treeParts n V es = (ufTreeParts n Vl es).map List.length`. * `uf_some_inv`: on success, Python blocks = connected components (`Reach (Adj es)`);
* `uf_some_label`: on success, two faces lie in one Python block iff they have the same
  label;
* `roots_eq_minima`, `minima_congr`, `partIdx_eq_iff`, `partIdx_eq_idx`: the part index of a
  face in the Python output (`{f: i for i, part in enumerate(parts) for f in part}`) and the
  roots of the labelling.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.ExteriorTest.UnionFind

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (iteT iteF)
open ConvexUnfolding.SectionI.ExteriorTest.LabelStable

/-! ### The Python model -/

/-- Block name of `v` (Python `DSU.find`, as a partition). -/
def ufFind (rep : List Nat) (v : Nat) : Nat := rep.getD v v

/-- Python `DSU.join`: `none` (Python `False`) when both ends are in one block. -/
def ufJoin (rep : List Nat) (p : Nat × Nat) : Option (List Nat) :=
  if ufFind rep p.1=ufFind rep p.2 then none
  else some (rep.map (fun c => if c=ufFind rep p.1 then ufFind rep p.2 else c))

/-- Python loop `for e in selected: ... if not uf.join(*ff): return None`. -/
def ufRun : List Nat → List (Nat × Nat) → Option (List Nat)
  | rep, [] => some rep
  | rep, p::ps => match ufJoin rep p with
    | none => none
    | some r => ufRun r ps

/-- `f` is the least member of its block among `Vl`. -/
def isMin (c : Nat → Nat) (Vl : List Nat) (f : Nat) : Bool :=
  Vl.all (fun g => !decide (g<f) || c g != c f)

def minima (c : Nat → Nat) (Vl : List Nat) : List Nat := Vl.filter (isMin c Vl)

/-- Python `groups`, sorted by first element: one list per block, in the order of `Vl`. -/
def ufGroups (Vl : List Nat) (rep : List Nat) : List (List Nat) :=
  (minima (ufFind rep) Vl).map (fun f => Vl.filter (fun g => ufFind rep g==ufFind rep f))

/-- **Python `tree_parts`** on the vertex list `Vl` (sorted) and the filtered pairs `es`. -/
def ufTreeParts (n : Nat) (Vl : List Nat) (es : List (Nat × Nat)) : Option (List (List Nat)) :=
  (ufRun (List.range n) es).map (ufGroups Vl)

/-- Python `{f: i for i, part in enumerate(parts) for f in part}[f]` for a partition. -/
def partIdx (parts : List (List Nat)) (f : Nat) : Nat := parts.findIdx (fun part => part.contains f)

/-! ### Reachability after one more pair -/

theorem adj_snoc (d : List (Nat × Nat)) (p : Nat × Nat) (i j : Nat) :
    Adj (d++[p]) i j ↔ Adj d i j ∨ (i=p.1 ∧ j=p.2) ∨ (i=p.2 ∧ j=p.1) := by
  unfold Adj
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ((h|h)|(h|h))
    · exact Or.inl (Or.inl h)
    · subst h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl (Or.inr h)
    · subst h; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro ((h|h)|⟨rfl, rfl⟩|⟨rfl, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)

theorem reach_snoc (d : List (Nat × Nat)) (p : Nat × Nat) (u v : Nat) :
    Reach (Adj (d++[p])) u v ↔ Reach (Adj d) u v ∨ (Reach (Adj d) u p.1 ∧ Reach (Adj d) p.2 v) ∨
      (Reach (Adj d) u p.2 ∧ Reach (Adj d) p.1 v) := by
  have hsy : ∀ {a b : Nat}, Reach (Adj d) a b → Reach (Adj d) b a := fun h => reach_symm (adj_symm d) h
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl .refl
    | @step i j _ hij ih =>
      rcases (adj_snoc d p i j).mp hij with ha|⟨rfl, rfl⟩|⟨rfl, rfl⟩
      · rcases ih with h|⟨h1, h2⟩|⟨h1, h2⟩
        · exact Or.inl (.step h ha)
        · exact Or.inr (Or.inl ⟨h1, .step h2 ha⟩)
        · exact Or.inr (Or.inr ⟨h1, .step h2 ha⟩)
      · rcases ih with h|⟨h1, h2⟩|⟨h1, _⟩
        · exact Or.inr (Or.inl ⟨h, .refl⟩)
        · exact Or.inl (reach_trans h1 (hsy h2))
        · exact Or.inl h1
      · rcases ih with h|⟨h1, _⟩|⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨h, .refl⟩)
        · exact Or.inl h1
        · exact Or.inl (reach_trans h1 (hsy h2))
  · have hm : ∀ a b, Reach (Adj d) a b → Reach (Adj (d++[p])) a b :=
      fun a b => reach_mono (fun x y h => (adj_snoc d p x y).mpr (Or.inl h))
    have hp : Reach (Adj (d++[p])) p.1 p.2 := reach_single ((adj_snoc d p _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hp' : Reach (Adj (d++[p])) p.2 p.1 := reach_single ((adj_snoc d p _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    rintro (h|⟨h1, h2⟩|⟨h1, h2⟩)
    · exact hm _ _ h
    · exact reach_trans (reach_trans (hm _ _ h1) hp) (hm _ _ h2)
    · exact reach_trans (reach_trans (hm _ _ h1) hp') (hm _ _ h2)

/-! ### The partition invariant -/

/-- Python blocks are exactly the components of the pairs processed so far. -/
def J (n : Nat) (rep : List Nat) (d : List (Nat × Nat)) : Prop :=
  rep.length=n ∧ ∀ u v, u<n → v<n → (ufFind rep u=ufFind rep v ↔ Reach (Adj d) u v)

theorem reach_nil {u v : Nat} (h : Reach (Adj []) u v) : u=v := by
  induction h with
  | refl => rfl
  | step _ hij _ => rcases hij with h|h <;> simp at h

theorem ufFind_range (n v : Nat) (hv : v<n) : ufFind (List.range n) v=v := by
  unfold ufFind; rw [List.getD_eq_getElem?_getD, List.getElem?_range hv]; rfl

theorem J_init (n : Nat) : J n (List.range n) [] := by
  refine ⟨by simp, fun u v hu hv => ?_⟩
  rw [ufFind_range n u hu, ufFind_range n v hv]
  exact ⟨fun h => h ▸ .refl, reach_nil⟩

theorem ufFind_map (rep : List Nat) (g : Nat → Nat) (c : Nat) (hc : c<rep.length) :
    ufFind (rep.map g) c=g (ufFind rep c) := by
  unfold ufFind
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hc]
  rfl

theorem relabel_eq (a b x y : Nat) (_hab : a≠b) :
    ((if x=a then b else x)=(if y=a then b else y)) ↔ x=y ∨ (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  by_cases hx : x=a <;> by_cases hy : y=a
  · rw [iteT hx, iteT hy]; constructor <;> intro h <;> omega
  · rw [iteT hx, iteF hy]; constructor <;> intro h <;> omega
  · rw [iteF hx, iteT hy]; constructor <;> intro h <;> omega
  · rw [iteF hx, iteF hy]; constructor <;> intro h <;> omega

theorem J_join (n : Nat) (rep : List Nat) (d : List (Nat × Nat)) (p : Nat × Nat) (r : List Nat)
    (hJ : J n rep d) (hp1 : p.1<n) (hp2 : p.2<n) (hj : ufJoin rep p=some r) : J n r (d++[p]) := by
  obtain ⟨hl, hR⟩ := hJ
  unfold ufJoin at hj
  split at hj
  · simp at hj
  · next hne =>
    simp only [Option.some.injEq] at hj
    subst hj
    refine ⟨by simp [hl], fun u v hu hv => ?_⟩
    rw [ufFind_map _ _ u (by omega), ufFind_map _ _ v (by omega), relabel_eq _ _ _ _ hne, reach_snoc]
    have hsy : ∀ {a b : Nat}, Reach (Adj d) a b → Reach (Adj d) b a := fun h => reach_symm (adj_symm d) h
    rw [hR u v hu hv, hR u p.1 hu hp1, hR u p.2 hu hp2]
    constructor
    · rintro (h|⟨h1, h2⟩|⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, hsy ((hR v p.2 hv hp2).mp h2)⟩)
      · exact Or.inr (Or.inr ⟨h1, hsy ((hR v p.1 hv hp1).mp h2)⟩)
    · rintro (h|⟨h1, h2⟩|⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, (hR v p.2 hv hp2).mpr (hsy h2)⟩)
      · exact Or.inr (Or.inr ⟨h1, (hR v p.1 hv hp1).mpr (hsy h2)⟩)

/-- A redundant pair (both ends already connected) does not change the components. -/
theorem J_skip (n : Nat) (rep : List Nat) (d : List (Nat × Nat)) (p : Nat × Nat)
    (hJ : J n rep d) (hp1 : p.1<n) (hp2 : p.2<n) (hj : ufJoin rep p=none) : J n rep (d++[p]) := by
  obtain ⟨hl, hR⟩ := hJ
  unfold ufJoin at hj
  split at hj
  · next heq =>
    have h12 := (hR p.1 p.2 hp1 hp2).mp heq
    have hsy : ∀ {a b : Nat}, Reach (Adj d) a b → Reach (Adj d) b a := fun h => reach_symm (adj_symm d) h
    refine ⟨hl, fun u v hu hv => ?_⟩
    rw [hR u v hu hv, reach_snoc]
    constructor
    · exact fun h => Or.inl h
    · rintro (h|⟨h1, h2⟩|⟨h1, h2⟩)
      · exact h
      · exact reach_trans (reach_trans h1 h12) h2
      · exact reach_trans (reach_trans h1 (hsy h12)) h2
  · simp at hj

/-! ### The totalised run (skips and counts redundant pairs) -/

def qfRun : List Nat → List (Nat × Nat) → List Nat × Nat
  | rep, [] => (rep, 0)
  | rep, p::ps => match ufJoin rep p with
    | none => ((qfRun rep ps).1, (qfRun rep ps).2+1)
    | some r => qfRun r ps

theorem qfRun_none {rep : List Nat} {p : Nat × Nat} (ps : List (Nat × Nat)) (h : ufJoin rep p=none) :
    qfRun rep (p::ps)=((qfRun rep ps).1, (qfRun rep ps).2+1) := by simp [qfRun, h]

theorem qfRun_some {rep r : List Nat} {p : Nat × Nat} (ps : List (Nat × Nat)) (h : ufJoin rep p=some r) :
    qfRun rep (p::ps)=qfRun r ps := by simp [qfRun, h]

theorem ufRun_none {rep : List Nat} {p : Nat × Nat} (ps : List (Nat × Nat)) (h : ufJoin rep p=none) :
    ufRun rep (p::ps)=none := by simp [ufRun, h]

theorem ufRun_some {rep r : List Nat} {p : Nat × Nat} (ps : List (Nat × Nat)) (h : ufJoin rep p=some r) :
    ufRun rep (p::ps)=ufRun r ps := by simp [ufRun, h]

theorem uf_qf : ∀ (rep : List Nat) (es : List (Nat × Nat)),
    ufRun rep es=if (qfRun rep es).2=0 then some (qfRun rep es).1 else none
  | rep, [] => by simp [ufRun, qfRun]
  | rep, p::ps => by
    cases h : ufJoin rep p with
    | none => rw [ufRun_none ps h, qfRun_none ps h]; simp
    | some r => rw [ufRun_some ps h, qfRun_some ps h]; exact uf_qf r ps

theorem qf_inv (n : Nat) : ∀ (es d : List (Nat × Nat)) (rep : List Nat),
    (∀ p, p∈es → p.1<n ∧ p.2<n) → J n rep d → J n (qfRun rep es).1 (d++es)
  | [], d, rep, _, hJ => by simpa [qfRun] using hJ
  | p::ps, d, rep, hes, hJ => by
    have hp := hes p (by simp)
    have hps : ∀ q, q∈ps → q.1<n ∧ q.2<n := fun q hq => hes q (by simp [hq])
    rw [show d++p::ps=(d++[p])++ps by simp]
    cases hj : ufJoin rep p with
    | none => rw [qfRun_none ps hj]; exact qf_inv n ps (d++[p]) rep hps (J_skip n rep d p hJ hp.1 hp.2 hj)
    | some r => rw [qfRun_some ps hj]; exact qf_inv n ps (d++[p]) r hps (J_join n rep d p r hJ hp.1 hp.2 hj)

/-! ### Counting blocks -/

theorem isMin_iff (c : Nat → Nat) (Vl : List Nat) (f : Nat) :
    isMin c Vl f=true ↔ ∀ g, g∈Vl → g<f → c g≠c f := by
  unfold isMin
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    bne_iff_ne, ne_eq]
  constructor
  · intro h g hg hlt; rcases h g hg with h|h
    · exact absurd hlt h
    · exact h
  · intro h g hg
    by_cases hlt : g<f
    · exact Or.inr (h g hg hlt)
    · exact Or.inl hlt

theorem exists_min (c : Nat → Nat) (Vl : List Nat) : ∀ k f, f<k → f∈Vl →
    ∃ m, m∈Vl ∧ isMin c Vl m=true ∧ c m=c f
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k+1, f, hk, hf => by
    by_cases hm : isMin c Vl f=true
    · exact ⟨f, hf, hm, rfl⟩
    · have : ∃ g, g∈Vl ∧ g<f ∧ c g=c f := by
        apply Classical.byContradiction
        intro hno
        apply hm
        rw [isMin_iff]
        intro g hg hlt heq
        exact hno ⟨g, hg, hlt, heq⟩
      obtain ⟨g, hg, hlt, heq⟩ := this
      obtain ⟨m, hmV, hmm, hmc⟩ := exists_min c Vl k g (by omega) hg
      exact ⟨m, hmV, hmm, hmc.trans heq⟩

theorem min_unique (c : Nat → Nat) (Vl : List Nat) {m m' : Nat} (hm : m∈Vl) (hm' : m'∈Vl)
    (h1 : isMin c Vl m=true) (h2 : isMin c Vl m'=true) (he : c m=c m') : m=m' := by
  rw [isMin_iff] at h1 h2
  rcases Nat.lt_trichotomy m m' with h|h|h
  · exact absurd he (h2 m hm h)
  · exact h
  · exact absurd he.symm (h1 m' hm' h)

theorem minima_congr (c c' : Nat → Nat) (Vl : List Nat)
    (h : ∀ u v, u∈Vl → v∈Vl → (c u=c v ↔ c' u=c' v)) : minima c Vl=minima c' Vl := by
  unfold minima
  apply List.filter_congr
  intro f hf
  apply Bool.eq_iff_iff.mpr
  rw [isMin_iff, isMin_iff]
  constructor
  · intro H g hg hlt he; exact H g hg hlt ((h g f hg hf).mpr he)
  · intro H g hg hlt he; exact H g hg hlt ((h g f hg hf).mp he)

theorem filter_remove_one {p : Nat → Bool} {M : Nat} : ∀ (l : List Nat), l.Nodup → M∈l → p M=true →
    (l.filter p).length=(l.filter (fun f => p f && f != M)).length+1
  | [], _, hM, _ => by simp at hM
  | x::t, hnd, hM, hp => by
    have hnd' : t.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hx : x=M
    · subst hx
      have hnot : x∉t := (List.nodup_cons.mp hnd).1
      have hcg : t.filter (fun f => p f && f != x)=t.filter p := by
        apply List.filter_congr
        intro y hy
        have : y≠x := fun h => hnot (h ▸ hy)
        simp [this]
      simp only [List.filter_cons, hp, ite_true, bne_self_eq_false, Bool.and_false,
        Bool.false_eq_true, ite_false, List.length_cons, hcg]
    · have hMt : M∈t := by
        rcases List.mem_cons.mp hM with h|h
        · exact absurd h.symm hx
        · exact h
      have ih := filter_remove_one t hnd' hMt hp
      have hb : (x != M)=true := by simp [hx]
      by_cases hpx : p x=true
      · simp only [List.filter_cons, hpx, hb, Bool.and_self, ite_true, List.length_cons, ih]
      · simp only [List.filter_cons, hpx, Bool.false_and, Bool.false_eq_true, ite_false, ih]

/-- Merging two blocks removes exactly one block minimum. -/
theorem minima_merge (c c' : Nat → Nat) (Vl : List Nat) (hnd : Vl.Nodup) (a b : Nat)
    (ha : a∈Vl) (hb : b∈Vl) (hab : c a≠c b)
    (h : ∀ u v, u∈Vl → v∈Vl → (c' u=c' v ↔ c u=c v ∨ (c u=c a ∧ c v=c b) ∨ (c u=c b ∧ c v=c a))) :
    (minima c' Vl).length+1=(minima c Vl).length := by
  obtain ⟨ma, hmaV, hmaM, hmac⟩ := exists_min c Vl (a+1) a (by omega) ha
  obtain ⟨mb, hmbV, hmbM, hmbc⟩ := exists_min c Vl (b+1) b (by omega) hb
  have hne : ma≠mb := fun he => hab (by rw [← hmac, ← hmbc, he])
  let M := max ma mb
  have hMV : M∈Vl := by
    simp only [M, Nat.max_def]; split
    · exact hmbV
    · exact hmaV
  have hMM : isMin c Vl M=true := by
    simp only [M, Nat.max_def]; split
    · exact hmbM
    · exact hmaM
  have hclaim : ∀ f, f∈Vl → isMin c' Vl f=(isMin c Vl f && f != M) := by
    intro f hf
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    rw [isMin_iff, isMin_iff]
    constructor
    · intro H
      refine ⟨fun g hg hlt he => H g hg hlt ((h g f hg hf).mpr (Or.inl he)), fun hfM => ?_⟩
      rcases Nat.lt_or_gt_of_ne hne with hl|hl
      · have hfm : f=mb := by simp only [M, Nat.max_def] at hfM; rw [hfM]; simp; omega
        subst hfm
        exact H ma hmaV hl ((h ma _ hmaV hf).mpr (Or.inr (Or.inl ⟨hmac, hmbc⟩)))
      · have hfm : f=ma := by simp only [M, Nat.max_def] at hfM; rw [hfM]; split <;> omega
        subst hfm
        exact H mb hmbV hl ((h mb _ hmbV hf).mpr (Or.inr (Or.inr ⟨hmbc, hmac⟩)))
    · rintro ⟨H, hfM⟩ g hg hlt he
      rcases (h g f hg hf).mp he with h1|⟨h1, h2⟩|⟨h1, h2⟩
      · exact H g hg hlt h1
      · -- `f` is the minimum of `b`'s block, `g` lies in `a`'s block
        have hfb : f=mb := min_unique c Vl hf hmbV ((isMin_iff c Vl f).mpr H) hmbM (h2.trans hmbc.symm)
        have hag : ma≤g := by
          apply Classical.byContradiction; intro hlt'
          exact (isMin_iff c Vl ma).mp hmaM g hg (by omega) (h1.trans hmac.symm)
        apply hfM; simp only [M, Nat.max_def]; split <;> omega
      · have hfa : f=ma := min_unique c Vl hf hmaV ((isMin_iff c Vl f).mpr H) hmaM (h2.trans hmac.symm)
        have hbg : mb≤g := by
          apply Classical.byContradiction; intro hlt'
          exact (isMin_iff c Vl mb).mp hmbM g hg (by omega) (h1.trans hmbc.symm)
        apply hfM; simp only [M, Nat.max_def]; split <;> omega
  unfold minima
  rw [List.filter_congr hclaim]
  exact (filter_remove_one Vl hnd hMV hMM).symm

/-- Counting through the totalised run: each joining pair removes one block. -/
theorem qf_count (n : Nat) (Vl : List Nat) (hnd : Vl.Nodup) (hVl : ∀ v, v∈Vl → v<n) :
    ∀ (es d : List (Nat × Nat)) (rep : List Nat), (∀ p, p∈es → p.1∈Vl ∧ p.2∈Vl) → J n rep d →
      (minima (ufFind (qfRun rep es).1) Vl).length+es.length=
        (minima (ufFind rep) Vl).length+(qfRun rep es).2
  | [], _, _, _, _ => by simp [qfRun]
  | p::ps, d, rep, hes, hJ => by
    have hp := hes p (by simp)
    have hps : ∀ q, q∈ps → q.1∈Vl ∧ q.2∈Vl := fun q hq => hes q (by simp [hq])
    have hlt : ∀ q, q∈ps → q.1<n ∧ q.2<n := fun q hq => ⟨hVl _ (hps q hq).1, hVl _ (hps q hq).2⟩
    simp only [List.length_cons]
    cases hj : ufJoin rep p with
    | none =>
      rw [qfRun_none ps hj]
      have := qf_count n Vl hnd hVl ps (d++[p]) rep hps (J_skip n rep d p hJ (hVl _ hp.1) (hVl _ hp.2) hj)
      dsimp only; omega
    | some r =>
      rw [qfRun_some ps hj]
      have hJ' := J_join n rep d p r hJ (hVl _ hp.1) (hVl _ hp.2) hj
      have ih := qf_count n Vl hnd hVl ps (d++[p]) r hps hJ'
      have hl := hJ.1
      unfold ufJoin at hj
      split at hj
      · simp at hj
      · next hne =>
        simp only [Option.some.injEq] at hj
        have hm := minima_merge (ufFind rep) (ufFind r) Vl hnd p.1 p.2 hp.1 hp.2 hne (by
          intro u v hu hv
          rw [← hj, ufFind_map _ _ u (by have := hVl u hu; omega),
            ufFind_map _ _ v (by have := hVl v hv; omega), relabel_eq _ _ _ _ hne])
        omega

/-! ### Roots of the labelling are the block minima -/

theorem roots_eq_minima (n : Nat) (V : Nat → Bool) (es : List (Nat × Nat))
    (hes : ∀ p, p∈es → p.1<n ∧ p.2<n ∧ V p.1=true ∧ V p.2=true) :
    roots n V (labels n es)=minima (labAt (labels n es)) ((List.range n).filter V) := by
  have hs := labels_stable n es (fun p hp => ⟨(hes p hp).1, (hes p hp).2.1⟩)
  have hinv := labels_inv n es
  unfold roots minima
  rw [List.filter_filter]
  apply List.filter_congr
  intro q hq
  have hqn := List.mem_range.mp hq
  cases hV : V q
  · simp
  · simp only [Bool.true_and, Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    rw [isMin_iff]
    simp only [beq_iff_eq]
    constructor
    · intro hl g hg hlt he
      have := labels_le n es g
      omega
    · intro H
      apply Classical.byContradiction
      intro hne
      have hle := labels_le n es q
      have hin := reach_inside (V := V) (fun p hp => ⟨(hes p hp).2.2.1, (hes p hp).2.2.2⟩) (hinv q)
      have hrV : V (labAt (labels n es) q)=true := by
        rcases hin with h|h
        · exact absurd h.symm hne
        · exact h
      exact H _ (List.mem_filter.mpr ⟨List.mem_range.mpr (labels_lt n es q hqn), hrV⟩) (by omega)
        (stable_reach hs (hinv q)).symm

/-- Labels and Python blocks describe the same partition (`Reach`) on `range n`. -/
theorem label_iff_reach (n : Nat) (es : List (Nat × Nat)) (hes : ∀ p, p∈es → p.1<n ∧ p.2<n) (u v : Nat) :
    labAt (labels n es) u=labAt (labels n es) v ↔ Reach (Adj es) u v :=
  ⟨reach_of_label (labels_inv n es), stable_reach (labels_stable n es hes)⟩

/-! ### Main comparison -/

theorem minima_range (n : Nat) (Vl : List Nat) (hVl : ∀ v, v∈Vl → v<n) :
    minima (ufFind (List.range n)) Vl=Vl := by
  unfold minima
  apply List.filter_eq_self.mpr
  intro f hf
  rw [isMin_iff]
  intro g hg hlt he
  rw [ufFind_range n g (hVl g hg), ufFind_range n f (hVl f hf)] at he
  omega


theorem treeParts_eq_uf (n : Nat) (V : Nat → Bool) (es : List (Nat × Nat))
    (hes : ∀ p, p∈es → p.1<n ∧ p.2<n ∧ V p.1=true ∧ V p.2=true) :
    treeParts n V es=(ufTreeParts n ((List.range n).filter V) es).map List.length := by
  let Vl := (List.range n).filter V
  have hnd : Vl.Nodup := List.nodup_range.filter _
  have hVl : ∀ v, v∈Vl → v<n := fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1
  have hesV : ∀ p, p∈es → p.1∈Vl ∧ p.2∈Vl := fun p hp =>
    ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (hes p hp).1, (hes p hp).2.2.1⟩,
     List.mem_filter.mpr ⟨List.mem_range.mpr (hes p hp).2.1, (hes p hp).2.2.2⟩⟩
  have hlt : ∀ p, p∈es → p.1<n ∧ p.2<n := fun p hp => ⟨(hes p hp).1, (hes p hp).2.1⟩
  have hs := labels_stable n es hlt
  have hJ := qf_inv n es [] (List.range n) hlt (J_init n)
  simp only [List.nil_append] at hJ
  have hcnt := qf_count n Vl hnd hVl es [] (List.range n) hesV (J_init n)
  rw [minima_range n Vl hVl] at hcnt
  -- roots = minima of the final Python blocks
  have hroots : roots n V (labels n es)=minima (ufFind (qfRun (List.range n) es).1) Vl := by
    rw [roots_eq_minima n V es hes]
    apply minima_congr
    intro u v hu hv
    rw [label_iff_reach n es hlt u v, hJ.2 u v (hVl u hu) (hVl v hv)]
  have hcount : (List.range n).countP V=Vl.length := List.countP_eq_length_filter
  unfold treeParts ufTreeParts
  simp only [hs, Bool.true_and, uf_qf]
  rw [hroots, hcount]
  by_cases h0 : (qfRun (List.range n) es).2=0
  · rw [iteT h0]
    simp only [Option.map_some, ufGroups, List.length_map]
    rw [iteT (by simp only [beq_iff_eq]; omega)]
  · rw [iteF h0]
    simp only [Option.map_none]
    rw [iteF (by simp only [beq_iff_eq]; omega)]

/-- On success, Python's blocks are the connected components of the selected pairs. -/
theorem uf_some_inv (n : Nat) (es : List (Nat × Nat)) (hes : ∀ p, p∈es → p.1<n ∧ p.2<n) (rep : List Nat)
    (h : ufRun (List.range n) es=some rep) : J n rep es := by
  have hJ := qf_inv n es [] (List.range n) hes (J_init n)
  simp only [List.nil_append] at hJ
  rw [uf_qf] at h
  split at h
  · simp only [Option.some.injEq] at h; rw [← h]; exact hJ
  · simp at h

/-- On success, two faces lie in one Python block iff their labels agree. -/
theorem uf_some_label (n : Nat) (es : List (Nat × Nat)) (hes : ∀ p, p∈es → p.1<n ∧ p.2<n) (rep : List Nat)
    (h : ufRun (List.range n) es=some rep) (u v : Nat) (hu : u<n) (hv : v<n) :
    ufFind rep u=ufFind rep v ↔ labAt (labels n es) u=labAt (labels n es) v := by
  rw [(uf_some_inv n es hes rep h).2 u v hu hv, label_iff_reach n es hes]

/-! ### Part indices -/

theorem contains_filter (Vl : List Nat) (c : Nat → Nat) (m f : Nat) (hf : f∈Vl) :
    (Vl.filter (fun g => c g==c m)).contains f=(c m==c f) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_filter, beq_iff_eq]
  exact ⟨fun h => h.2.symm, fun h => ⟨hf, h.symm⟩⟩

theorem findIdx_congr' {α : Type} (p q : α → Bool) : ∀ (l : List α), (∀ x, x∈l → p x=q x) →
    l.findIdx p=l.findIdx q
  | [], _ => rfl
  | x::l, h => by
    simp only [List.findIdx_cons]
    rw [h x (by simp), findIdx_congr' p q l (fun y hy => h y (by simp [hy]))]

theorem partIdx_groups (Vl rep : List Nat) (f : Nat) (hf : f∈Vl) :
    partIdx (ufGroups Vl rep) f=(minima (ufFind rep) Vl).findIdx (fun m => ufFind rep m==ufFind rep f) := by
  unfold partIdx ufGroups
  rw [List.findIdx_map]
  apply findIdx_congr'
  intro m _
  simp only [Function.comp]
  exact contains_filter Vl (ufFind rep) m f hf

theorem minima_mem (c : Nat → Nat) (Vl : List Nat) (f : Nat) (hf : f∈Vl) :
    ∃ m, m∈minima c Vl ∧ c m=c f := by
  obtain ⟨m, hm, hmm, hmc⟩ := exists_min c Vl (f+1) f (by omega) hf
  exact ⟨m, List.mem_filter.mpr ⟨hm, hmm⟩, hmc⟩

/-- Two faces have the same Python part index iff they are in one block. -/
theorem partIdx_eq_iff (Vl rep : List Nat) (f g : Nat) (hf : f∈Vl) (hg : g∈Vl) :
    partIdx (ufGroups Vl rep) f=partIdx (ufGroups Vl rep) g ↔ ufFind rep f=ufFind rep g := by
  rw [partIdx_groups Vl rep f hf, partIdx_groups Vl rep g hg]
  constructor
  · intro he
    have ex : ∀ h, h∈Vl → (minima (ufFind rep) Vl).findIdx (fun m => ufFind rep m==ufFind rep h)<
        (minima (ufFind rep) Vl).length := by
      intro h hh
      obtain ⟨m, hm, hmc⟩ := minima_mem (ufFind rep) Vl h hh
      exact List.findIdx_lt_length_of_exists ⟨m, hm, by simp [hmc]⟩
    have h1 := List.findIdx_getElem (w := ex f hf)
    have h2 := List.findIdx_getElem (w := ex g hg)
    simp only [beq_iff_eq] at h1 h2
    simp only [he] at h1
    exact h1.symm.trans h2
  · intro he; simp only [he]

/-- The Python part index of a face is the position of its block minimum. -/
theorem partIdx_eq_idx (Vl rep : List Nat) (hnd : Vl.Nodup) (f : Nat) (hf : f∈Vl) (i : Nat)
    (hi : i<(minima (ufFind rep) Vl).length) :
    partIdx (ufGroups Vl rep) f=i ↔ ufFind rep f=ufFind rep (minima (ufFind rep) Vl)[i] := by
  rw [partIdx_groups Vl rep f hf, List.findIdx_eq hi]
  simp only [beq_iff_eq]
  have hmnd : (minima (ufFind rep) Vl).Nodup := hnd.filter _
  have hmin : ∀ j (hj : j<(minima (ufFind rep) Vl).length),
      (minima (ufFind rep) Vl)[j]∈Vl ∧ isMin (ufFind rep) Vl (minima (ufFind rep) Vl)[j]=true := by
    intro j hj
    exact List.mem_filter.mp (List.getElem_mem hj)
  constructor
  · rintro ⟨h, _⟩; exact h.symm
  · intro h
    refine ⟨h.symm, fun j hji => ?_⟩
    apply Bool.eq_false_iff.mpr
    intro hj'
    have hjl : j<(minima (ufFind rep) Vl).length := by omega
    have heq := min_unique (ufFind rep) Vl (hmin j hjl).1 (hmin i hi).1 (hmin j hjl).2 (hmin i hi).2
      (by simp only [beq_iff_eq] at hj'; rw [hj', h])
    have := (List.pairwise_iff_getElem.mp hmnd) j i hjl hi hji
    exact this heq

end ConvexUnfolding.SectionI.ExteriorTest.UnionFind
