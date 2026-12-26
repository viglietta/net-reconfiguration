module

public import ConvexUnfolding.Nets.Heights.Quadratic

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Relief responses: sparse evaluation and the birth interpolation identity

Module `ConvexUnfolding.Nets.Heights.Response`,
namespace `ConvexUnfolding.SectionI.Ext`.

Proved:
* `sparseHeights R` (a sparse association list computed birth by birth) and
  **`heightsAt_zero_sparse`**: `heightsAt reliefZero R v = ((sparseHeights R).lookup v).getD 0`
  for every relief vector `R` and label `v` (no hypotheses, no kernel computation);
* `respSparse j := sparseHeights (reliefUnit j 1)`, **`reliefResponse_sparse`** and
  **`reliefResponse_support`**: `reliefResponse j v ≠ 0 → v ∈ (respSparse j).map Prod.fst`;
* `births_ok` (one `decide +kernel` over the 136 active births): for every `k`, no later birth
  (index `> k`) has the vertex of birth `k`, and no birth of index `≥ k` has a parent of birth `k`
  as its vertex;
* **`heightsAt_birth`**: for every base heights `Hh`, reliefs `R` and `k < 136`, with
  `(z, (p0,p1,p2), (β0,β1,β2)) = activeBirths[k]`,
  `heightsAt Hh R z = β0·heightsAt Hh R p0 + β1·heightsAt Hh R p1 + β2·heightsAt Hh R p2 + R k`
  (final heights; Python `heights_at` interpolation). In particular
  **`reliefResponse_birth`**: the response of relief `j` at a birth `k ≠ j` is the
  β-interpolation of its parents' responses, and at `k = j` it is that interpolation plus `1`.

So the relief response `r_j` is, on the active births, the piecewise-linear interpolant
generated from the value `1` at `z_j` (its vertex support can be larger than `z_j` and its three
parents, since later births interpolate from supported parents: e.g. `r_0` has 68 supported
labels). That `r_j` changes the curvature only at `z_j` and its three parents is the geometric
consequence on the layout stars (each later birth lies at `Σβ p_parents`, so interpolation is
flat there); that consequence is **not** proved here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Ext

open ConvexUnfolding.SectionI.HGT

abbrev BirthRec := Nat × (Nat × Nat × Nat) × (Rat × Rat × Rat)

/-- Value of a sparse height list (`0` off the list). -/
def sem (S : List (Nat × Rat)) (v : Nat) : Rat := (S.lookup v).getD 0

/-- One birth on a sparse height list. -/
def sstep (S : List (Nat × Rat)) (b : BirthRec) (r : Rat) : List (Nat × Rat) :=
  if b.2.2.1*sem S b.2.1.1+b.2.2.2.1*sem S b.2.1.2.1+b.2.2.2.2*sem S b.2.1.2.2+r=0 ∧ (S.lookup b.1).isNone then S
  else (b.1, b.2.2.1*sem S b.2.1.1+b.2.2.2.1*sem S b.2.1.2.1+b.2.2.2.2*sem S b.2.1.2.2+r)::S

theorem sem_cons (S : List (Nat × Rat)) (k v : Nat) (x : Rat) : sem ((k,x)::S) v=if v=k then x else sem S v := by
  unfold sem
  rw [List.lookup_cons]
  by_cases h : v=k
  · subst h; simp
  · have : (v==k)=false := by simp [h]
    rw [this]; simp [h]

theorem sem_sstep (S : List (Nat × Rat)) (b : BirthRec) (r : Rat) : sem (sstep S b r)=birthStep (sem S) b r := by
  funext w
  unfold sstep birthStep
  split
  · rename_i h
    by_cases hw : w=b.1
    · subst hw
      have : sem S b.1=0 := by
        unfold sem; rw [Option.isNone_iff_eq_none.mp h.2]; rfl
      simp only [↓reduceIte]; rw [this, h.1]
    · simp [hw]
  · rw [sem_cons]

/-- Sparse heights generated from the zero base by the reliefs `R`. -/
def sparseHeights (R : Nat → Rat) : List (Nat × Rat) :=
  activeBirths.zipIdx.foldl (fun S p => sstep S p.1 (R p.2)) []

theorem fold_sem (R : Nat → Rat) : ∀ (l : List (BirthRec × Nat)) (S : List (Nat × Rat)),
    l.foldl (fun H p => birthStep H p.1 (R p.2)) (sem S)=sem (l.foldl (fun S p => sstep S p.1 (R p.2)) S)
  | [], _ => rfl
  | p::l, S => by
    simp only [List.foldl_cons]
    rw [←sem_sstep]; exact fold_sem R l _

theorem sem_nil : sem []=reliefZero := rfl

/-- **Sparse evaluation of the relief part of `heightsAt`.** -/
theorem heightsAt_zero_sparse (R : Nat → Rat) (v : Nat) :
    heightsAt reliefZero R v=((sparseHeights R).lookup v).getD 0 := by
  show heightsAt reliefZero R v=sem (sparseHeights R) v
  unfold heightsAt sparseHeights
  rw [←sem_nil,fold_sem]

/-- The sparse response of relief `j`. -/
def respSparse (j : Nat) : List (Nat × Rat) := sparseHeights (reliefUnit j 1)

theorem reliefResponse_sparse (j v : Nat) : reliefResponse j v=((respSparse j).lookup v).getD 0 :=
  heightsAt_zero_sparse _ v

/-- **Support of the relief response**: off the sparse list it vanishes. -/
theorem reliefResponse_support (j v : Nat) (h : reliefResponse j v≠0) : v∈(respSparse j).map Prod.fst := by
  rw [reliefResponse_sparse] at h
  cases hl : (respSparse j).lookup v with
  | none => rw [hl] at h; exact absurd rfl h
  | some x =>
    obtain ⟨l1,l2,he,_⟩ := List.lookup_eq_some_iff.mp hl
    rw [he]; exact List.mem_map.mpr ⟨(v,x),by simp,rfl⟩

/-! ## The birth interpolation identity -/

/-- Each birth vertex is not re-born later and no birth at or after `k` is a parent of `k`. -/
def birthsCheck : List BirthRec → Bool
  | [] => true
  | a::l => l.all (fun c => c.1!=a.1) &&
      (a::l).all (fun c => c.1!=a.2.1.1 && c.1!=a.2.1.2.1 && c.1!=a.2.1.2.2) && birthsCheck l

theorem births_ok : birthsCheck activeBirths=true := by decide +kernel

theorem fold_keep (R : Nat → Rat) (w : Nat) : ∀ (l : List BirthRec) (n : Nat) (H : Nat → Rat), (∀ c, c∈l → c.1≠w) →
    (l.zipIdx n).foldl (fun H p => birthStep H p.1 (R p.2)) H w=H w
  | [], _, _, _ => rfl
  | c::l, n, H, h => by
    rw [List.zipIdx_cons,List.foldl_cons,fold_keep R w l (n+1) _ (fun d hd => h d (by simp [hd]))]
    unfold birthStep
    simp only [show w≠c.1 from fun e => h c (by simp) e.symm,↓reduceIte]

theorem fold_birth (R : Nat → Rat) : ∀ (l : List BirthRec) (n : Nat) (H : Nat → Rat), birthsCheck l=true →
    ∀ k (hk : k<l.length),
    (l.zipIdx n).foldl (fun H p => birthStep H p.1 (R p.2)) H l[k].1=
      l[k].2.2.1*(l.zipIdx n).foldl (fun H p => birthStep H p.1 (R p.2)) H l[k].2.1.1+
      l[k].2.2.2.1*(l.zipIdx n).foldl (fun H p => birthStep H p.1 (R p.2)) H l[k].2.1.2.1+
      l[k].2.2.2.2*(l.zipIdx n).foldl (fun H p => birthStep H p.1 (R p.2)) H l[k].2.1.2.2+R (n+k)
  | [], _, _, _, k, hk => by simp at hk
  | a::l, n, H, hc, k, hk => by
    unfold birthsCheck at hc
    simp only [Bool.and_eq_true,List.all_eq_true,bne_iff_ne,ne_eq] at hc
    obtain ⟨⟨hnew,hpar⟩,hrest⟩ := hc
    rw [List.zipIdx_cons,List.foldl_cons]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero,Nat.add_zero]
      have hp := hpar a (by simp)
      rw [fold_keep R a.1 l (n+1) _ (fun c hc => hnew c hc),
        fold_keep R a.2.1.1 l (n+1) _ (fun c hc => (hpar c (by simp [hc])).1.1),
        fold_keep R a.2.1.2.1 l (n+1) _ (fun c hc => (hpar c (by simp [hc])).1.2),
        fold_keep R a.2.1.2.2 l (n+1) _ (fun c hc => (hpar c (by simp [hc])).2)]
      unfold birthStep
      simp only [↓reduceIte,show a.2.1.1≠a.1 from fun e => hp.1.1 e.symm,show a.2.1.2.1≠a.1 from fun e => hp.1.2 e.symm,
        show a.2.1.2.2≠a.1 from fun e => hp.2 e.symm]
    | succ k =>
      simp only [List.getElem_cons_succ]
      rw [show n+(k+1)=(n+1)+k by omega]
      exact fold_birth R l (n+1) _ hrest k (by simp at hk; omega)

/-- **Birth interpolation (final heights):** at every active birth `k`,
`heightsAt Hh R z_k = β0 h(p0) + β1 h(p1) + β2 h(p2) + R k`, with `h = heightsAt Hh R`. -/
theorem heightsAt_birth (Hh R : Nat → Rat) (k : Nat) (hk : k<activeBirths.length) :
    heightsAt Hh R activeBirths[k].1=
      activeBirths[k].2.2.1*heightsAt Hh R activeBirths[k].2.1.1+
      activeBirths[k].2.2.2.1*heightsAt Hh R activeBirths[k].2.1.2.1+
      activeBirths[k].2.2.2.2*heightsAt Hh R activeBirths[k].2.1.2.2+R k := by
  have := fold_birth R activeBirths 0 Hh births_ok k hk
  rw [Nat.zero_add] at this
  exact this

/-- **Relief responses at the births:** `r_j(z_k) = Σ β r_j(parents_k) + [k = j]`. -/
theorem reliefResponse_birth (j k : Nat) (hk : k<activeBirths.length) :
    reliefResponse j activeBirths[k].1=
      activeBirths[k].2.2.1*reliefResponse j activeBirths[k].2.1.1+
      activeBirths[k].2.2.2.1*reliefResponse j activeBirths[k].2.1.2.1+
      activeBirths[k].2.2.2.2*reliefResponse j activeBirths[k].2.1.2.2+(if k=j then 1 else 0) := by
  unfold reliefResponse
  rw [heightsAt_birth reliefZero (reliefUnit j 1) k hk]
  rfl

end ConvexUnfolding.SectionI.Ext
