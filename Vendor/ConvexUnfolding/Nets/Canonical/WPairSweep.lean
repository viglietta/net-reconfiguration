module

public import ConvexUnfolding.Nets.PropW.IdentCore
public import ConvexUnfolding.Nets.PropW.FieldRun

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Completeness of a sweep over the two fixed W layouts

Faces are ranked by their least horizontal coordinate. The cutoff of each
face certifies separation from every later rank beyond the cutoff. Before
the cutoff, each entry certifies strict separation on an integer axis or
names the exact unordered pair in the inherited touching-core table.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.SectionI.PropW.IdentCheck ConvexUnfolding.SectionI.PropW.Rows

noncomputable section

structure WSweep where
  rank : Nat → Nat
  face : Nat → Nat
  cut : Nat → Nat
  low : Nat → Int
  high : Nat → Int
  bottom : Nat → Int
  top : Nat → Int
  next : Nat → Nat → Nat

def wNearAxis (fc : Nat → Tri3) (a b q : Nat) : IPt :=
  if q=0 then (1,0) else if q=1 then (-1,0) else
    let tag := q-2
    let who := if tag/6=0 then a else b
    let k := tag/2%3
    let p := pt (cid fc who k)
    let t := pt (cid fc who ((k+1)%3))
    if tag%2=0 then (t.1-p.1,t.2-p.2) else (p.1-t.1,p.2-t.2)

def wStrict (fc : Nat → Tri3) (a b : Nat) (u : IPt) : Prop :=
  ∀ k, k<3 → ∀ l, l<3 → 0<isd u (pt (cid fc a k)) (pt (cid fc b l))

def wNear (fc : Nat → Tri3) (ce : Nat → CoreE) (m a b q : Nat) : Bool :=
  if q<14 then
    let u := wNearAxis fc a b q
    (List.range 3).all (fun k => (List.range 3).all (fun l =>
      decide (0<isd u (pt (cid fc a k)) (pt (cid fc b l)))))
  else
    let h := q-14
    let c := ce h
    decide (h<m ∧ ((c.1=a ∧ c.2.1=b) ∨ (c.1=b ∧ c.2.1=a)))

def wOrdered (fc : Nat → Tri3) (S : WSweep) (n i : Nat) : Bool :=
  decide (S.rank i<n ∧ S.face (S.rank i)=i ∧ S.face i<n ∧ i<S.cut i ∧ S.cut i≤n) &&
    decide (i+1≥n ∨ S.low i≤S.low (i+1)) &&
    decide (S.cut i=n ∨ S.high i<S.low (S.cut i)) &&
    (List.range 3).all (fun k => decide (S.low i≤(pt (cid fc (S.face i) k)).1 ∧
      (pt (cid fc (S.face i) k)).1≤S.high i ∧ S.bottom i≤(pt (cid fc (S.face i) k)).2 ∧
      (pt (cid fc (S.face i) k)).2≤S.top i))

def wNearRow (fc : Nat → Tri3) (S : WSweep) (ce : Nat → CoreE) (m i : Nat) : Bool :=
  (List.range' (i+1) (S.cut i-(i+1))).all (fun j =>
    let q := S.next i (j-i-1)
    if q=0 then decide (S.top i<S.bottom j)
    else if q=1 then decide (S.top j<S.bottom i)
    else wNear fc ce m (S.face i) (S.face j) q)

def WCovered (fc : Nat → Tri3) (ce : Nat → CoreE) (m a b : Nat) : Prop :=
  (∃ u, wStrict fc a b u) ∨ ∃ h, h<m ∧
    (((ce h).1=a ∧ (ce h).2.1=b) ∨ ((ce h).1=b ∧ (ce h).2.1=a))

private theorem w_near_sound (fc : Nat → Tri3) (ce : Nat → CoreE) (m a b q : Nat)
    (h : wNear fc ce m a b q=true) : WCovered fc ce m a b := by
  unfold wNear at h
  split at h
  · refine Or.inl ⟨wNearAxis fc a b q,?_⟩
    intro k hk l hl
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk)) l (List.mem_range.mpr hl))
  · exact Or.inr ⟨q-14,of_decide_eq_true h⟩

private theorem w_covered_swap (fc : Nat → Tri3) (ce : Nat → CoreE) (m a b : Nat)
    (h : WCovered fc ce m a b) : WCovered fc ce m b a := by
  rcases h with ⟨u,hu⟩ | ⟨j,hj,h⟩
  · refine Or.inl ⟨(-u.1,-u.2),?_⟩
    intro k hk l hl
    specialize hu l hl k hk
    unfold isd at *
    grind
  · exact Or.inr ⟨j,hj,h.symm⟩

private theorem w_sorted_low (f : Nat → Int) (n : Nat)
    (h : ∀ i, i+1<n → f i≤f (i+1)) (i j : Nat) (hij : i≤j) (hj : j<n) : f i≤f j := by
  induction j with
  | zero => have e : i=0 := by omega
            rw [e]
            exact Int.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]; exact Int.le_refl _
    · exact Int.le_trans (ih (by omega) (by omega)) (h j hj)

/-- Every pair of different physical W face indices is strictly separated or occurs in the original core. -/
theorem w_sweep_complete (fc : Nat → Tri3) (S : WSweep) (ce : Nat → CoreE) (n m : Nat)
    (hs : ∀ i, i<n → wOrdered fc S n i=true) (hr : ∀ i, i<n → wNearRow fc S ce m i=true)
    (a b : Nat) (ha : a<n) (hb : b<n) (hn : a≠b) : WCovered fc ce m a b := by
  have ho (i : Nat) (hi : i<n) := hs i hi
  simp only [wOrdered,Bool.and_eq_true,decide_eq_true_eq] at ho
  have mono (i : Nat) (hi : i+1<n) : S.low i≤S.low (i+1) :=
    (ho i (by omega)).1.1.2.resolve_left (by omega)
  have bound (i : Nat) (hi : i<n) (k : Nat) (hk : k<3) :=
    of_decide_eq_true (List.all_eq_true.mp (ho i hi).2 k (List.mem_range.mpr hk))
  have pair (i j : Nat) (hi : i<n) (hj : j<n) (hij : i<j) : WCovered fc ce m (S.face i) (S.face j) := by
    by_cases hc : j<S.cut i
    · have hmem : j∈List.range' (i+1) (S.cut i-(i+1)) := List.mem_range'_1.mpr ⟨by omega,by omega⟩
      have h := List.all_eq_true.mp (hr i hi) j hmem
      dsimp only at h
      split at h
      · have hy := of_decide_eq_true h
        refine Or.inl ⟨(1,0),?_⟩
        intro k hk l hl
        have h0 := (bound i hi k hk).2.2.2
        have h1 := (bound j hj l hl).2.2.1
        simp only [isd,Int.zero_mul,Int.one_mul]
        omega
      · split at h
        · have hy := of_decide_eq_true h
          refine Or.inl ⟨(-1,0),?_⟩
          intro k hk l hl
          have h0 := (bound i hi k hk).2.2.1
          have h1 := (bound j hj l hl).2.2.2
          simp only [isd,Int.zero_mul,Int.neg_one_mul]
          omega
        · exact w_near_sound fc ce m _ _ _ h
    · have hf : S.high i<S.low (S.cut i) := (ho i hi).1.2.resolve_left (by omega)
      have hm := w_sorted_low S.low n mono (S.cut i) j (by omega) hj
      refine Or.inl ⟨(0,-1),?_⟩
      intro k hk l hl
      have h0 := (bound i hi k hk).2.1
      have h1 := (bound j hj l hl).1
      simp only [isd,Int.zero_mul,Int.neg_one_mul]
      omega
  obtain ⟨hai,hae,_,_,_⟩ := (ho a ha).1.1.1
  obtain ⟨hbi,hbe,_,_,_⟩ := (ho b hb).1.1.1
  have hne : S.rank a≠S.rank b := fun e => hn (hae.symm.trans ((congrArg S.face e).trans hbe))
  by_cases h : S.rank a<S.rank b
  · simpa only [hae,hbe] using pair _ _ hai hbi h
  · simpa only [hae,hbe] using w_covered_swap fc ce m _ _ (pair _ _ hbi hai (by omega))

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_sweep_complete
