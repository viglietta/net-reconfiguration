module

public import ConvexUnfolding.Nets.Validation.FaceOrder

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# (D) Distinct sorted face triples of `fullLabels N`

Module `ConvexUnfolding.Nets.Validation.DistinctFaces`.

**What is proved.** `fullLabels_sorted_nodup`: for every `N ≥ 1`,
`((SourceReferenceSplice.fullLabels N).map Con.sortLabel).Nodup`; and `distinct_faces`, the
same on every valid word (`srcN x = 3r ≥ 1`), which is hypothesis (D) of `theoremV_of_rows`.

Proof: `splice F S` is a permutation of `S ++ F.drop 1` (`splice_perm`).
* Fixed part: the 1797 retained reference triples have distinct sorted triples. This is one
  `decide +kernel` check (`base_keys_sorted`, a fuel-bounded merge sort of injective keys
  followed by a strict-increase test; `msortF_perm` makes the check sound for any fuel).
  `sourceShift N` is strictly monotone, so it commutes with sorting (`sortLabel_map_mono`) and
  preserves distinctness.
* Source part: induction over `SourceRows.labels` (`source_rows`).
* Disjointness: source triples have largest label in `[285, 285+N)`, while shifted fixed
  labels avoid that interval.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Val

open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionC (HistoryPlan.Labels)

/-! ## 1. Small list facts -/

theorem nodup_of_map {α β : Type} (f : α → β) (l : List α) (h : (l.map f).Nodup) : l.Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map] at h
  exact h.imp (fun h e => h (by rw [e]))

theorem nodup_map_of_inj {α β : Type} (f : α → β) (l : List α) (hf : ∀ a b, f a=f b → a=b)
    (h : l.Nodup) : (l.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact h.imp (fun h e => h (hf _ _ e))

/-- Merge with fuel (always a permutation of the concatenation). -/
def mergeF : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs++ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | f+1, x::xs, y::ys => if x≤y then x::mergeF f xs (y::ys) else y::mergeF f (x::xs) ys

theorem mergeF_perm (f : Nat) (xs ys : List Nat) : (mergeF f xs ys).Perm (xs++ys) := by
  induction f generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ f ih =>
    cases xs with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      cases ys with
      | nil => simp only [mergeF,List.append_nil]; exact List.Perm.refl _
      | cons y ys =>
        unfold mergeF
        split
        · exact (List.perm_cons x).mpr (ih xs (y::ys))
        · exact ((List.perm_cons y).mpr (ih (x::xs) ys)).trans List.perm_middle.symm

def splitAlt : List Nat → List Nat × List Nat
  | [] => ([],[])
  | [x] => ([x],[])
  | x::y::r => ((x::(splitAlt r).1),(y::(splitAlt r).2))

theorem splitAlt_perm : ∀ l : List Nat, ((splitAlt l).1++(splitAlt l).2).Perm l
  | [] => List.Perm.refl _
  | [x] => List.Perm.refl _
  | x::y::r => by
    simp only [splitAlt,List.cons_append]
    exact (List.perm_cons x).mpr (List.perm_middle.trans ((List.perm_cons y).mpr (splitAlt_perm r)))

/-- Merge sort with depth fuel (always a permutation of its input). -/
def msortF : Nat → List Nat → List Nat
  | 0, l => l
  | d+1, l => mergeF l.length (msortF d (splitAlt l).1) (msortF d (splitAlt l).2)

theorem msortF_perm (d : Nat) (l : List Nat) : (msortF d l).Perm l := by
  induction d generalizing l with
  | zero => exact List.Perm.refl _
  | succ d ih =>
    exact (mergeF_perm _ _ _).trans (((ih _).append (ih _)).trans (splitAlt_perm l))

def strictInc : List Nat → Bool
  | x::y::r => decide (x<y) && strictInc (y::r)
  | _ => true

theorem pairwise_of_strictInc : ∀ l : List Nat, strictInc l=true → l.Pairwise (·<·)
  | [] => fun _ => List.Pairwise.nil
  | [x] => fun _ => List.pairwise_singleton _ x
  | x::y::r => by
    intro h
    simp only [strictInc,Bool.and_eq_true,decide_eq_true_eq] at h
    have ih := pairwise_of_strictInc (y::r) h.2
    refine List.Pairwise.cons ?_ ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hz)

theorem nodup_of_sorted_check (d : Nat) (l : List Nat) (h : strictInc (msortF d l)=true) : l.Nodup :=
  ((msortF_perm d l).nodup_iff).mp ((pairwise_of_strictInc _ h).imp Nat.ne_of_lt)

/-! ## 2. Sorted label triples -/

theorem sortLabel_sorted (x y z : Nat) :
    (Con.sortLabel (x,y,z)).a≤(Con.sortLabel (x,y,z)).b ∧ (Con.sortLabel (x,y,z)).b≤(Con.sortLabel (x,y,z)).c := by
  delta Con.sortLabel; simp only; omega

theorem sortLabel_eq (x y z a b c : Nat) (hab : a≤b) (hbc : b≤c)
    (hp : (a=x ∧ b=y ∧ c=z) ∨ (a=x ∧ b=z ∧ c=y) ∨ (a=y ∧ b=x ∧ c=z) ∨ (a=y ∧ b=z ∧ c=x) ∨
      (a=z ∧ b=x ∧ c=y) ∨ (a=z ∧ b=y ∧ c=x)) : Con.sortLabel (x,y,z)=⟨a,b,c⟩ := by
  delta Con.sortLabel; simp only [FacetLabel.mk.injEq]; omega

/-- Componentwise image of a label triple. -/
def mapFL (f : Nat → Nat) (t : FacetLabel) : FacetLabel := ⟨f t.a,f t.b,f t.c⟩

theorem sortLabel_map_mono (f : Nat → Nat) (hf : ∀ v w, v≤w → f v≤f w) (x y z : Nat) :
    Con.sortLabel (f x,f y,f z)=mapFL f (Con.sortLabel (x,y,z)) := by
  have hs := sortLabel_sorted x y z
  have hc := sortLabel_cases x y z
  unfold mapFL
  apply sortLabel_eq _ _ _ _ _ _ (hf _ _ hs.1) (hf _ _ hs.2)
  rcases hc with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
    rw [h1,h2,h3] <;> simp

theorem sourceShift_mono (n v w : Nat) (h : v≤w) :
    SectionC.FixedGuardConstruction.sourceShift n v≤SectionC.FixedGuardConstruction.sourceShift n w := by
  unfold SectionC.FixedGuardConstruction.sourceShift; split <;> split <;> omega

/-! ## 3. The fixed part: a kernel check on the frozen reference array -/

/-- Injective key of a triple with components below `1000`. -/
def tkey (t : FacetLabel) : Nat := t.a*1000000+t.b*1000+t.c

theorem base_keys_sorted : strictInc (msortF 12
    ((SectionC.ReferenceOrderData.referenceArray.toList.drop 1).map
      (fun q => tkey (Con.sortLabel q))))=true := by decide +kernel

theorem base_nodup :
    ((SectionC.ReferenceOrderData.referenceArray.toList.drop 1).map Con.sortLabel).Nodup := by
  have h := nodup_of_sorted_check _ _ base_keys_sorted
  rw [show (fun q => tkey (Con.sortLabel q))=tkey ∘ Con.sortLabel from rfl,←List.map_map] at h
  exact nodup_of_map tkey _ h


/-! ## 4. The source rows -/

theorem source_rows (n : Nat) : ∀ p q, 2≤p → p<q →
    (∀ t, t∈(SectionD.SourceRows.labels p q n).map Con.sortLabel →
      (t.b=1 ∨ p≤t.b) ∧ ((n=0 ∧ t.c=p) ∨ (q≤t.c ∧ t.c<q+n))) ∧
    ((SectionD.SourceRows.labels p q n).map Con.sortLabel).Nodup := by
  induction n with
  | zero =>
    intro p q hp hpq
    simp only [SectionD.SourceRows.labels,List.map_cons,List.map_nil]
    rw [sortLabel_eq 0 1 p 0 1 p (by omega) (by omega) (by omega)]
    refine ⟨?_,by simp⟩
    intro t ht
    rw [List.mem_singleton] at ht
    subst ht
    simp
  | succ n ih =>
    intro p q hp hpq
    simp only [SectionD.SourceRows.labels,List.map_cons]
    rw [sortLabel_eq p 0 q 0 p q (by omega) (by omega) (by omega),
      sortLabel_eq 1 p q 1 p q (by omega) (by omega) (by omega)]
    obtain ⟨hinv,hnd⟩ := ih q (q+1) (by omega) (by omega)
    refine ⟨?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · simp only; omega
      rcases List.mem_cons.mp ht with rfl | ht
      · simp only; omega
      have := hinv t ht
      omega
    · refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,hnd⟩⟩
      · intro h
        rcases List.mem_cons.mp h with h | h
        · simp only [FacetLabel.mk.injEq] at h; omega
        · have := hinv _ h; simp only at this; omega
      · intro h
        have := hinv _ h; simp only at this; omega

/-! ## 5. Distinct sorted triples of `fullLabels N` -/

theorem splice_perm {α : Type} [BEq α] [LawfulBEq α] (F S : List α) :
    (SectionD.SourceReferenceSplice.splice F S).Perm (S++F.drop 1) := by
  unfold SectionD.SourceReferenceSplice.splice
  rw [List.perm_iff_count]
  intro a
  have h1 := congrArg (List.count a) (List.take_append_drop 1 S)
  have h2 := congrArg (List.count a) (SectionD.SourceReferenceSplice.retained_partition F)
  simp only [List.count_append] at *
  omega

theorem fixed_sorted_eq (n : Nat) :
    ((SectionD.SourceReferenceSplice.fixedLabels n).map Con.sortLabel).drop 1=
      ((SectionC.ReferenceOrderData.referenceArray.toList.drop 1).map Con.sortLabel).map
        (mapFL (SectionC.FixedGuardConstruction.sourceShift n)) := by
  unfold SectionD.SourceReferenceSplice.fixedLabels
  rw [List.map_map,List.map_map,←List.map_drop]
  apply List.map_congr_left
  intro q _
  obtain ⟨x,y,z⟩ := q
  exact sortLabel_map_mono _ (sourceShift_mono n) x y z

/-- **(D) Distinct sorted face triples.** For every `N ≥ 1` the sorted label triples of
`fullLabels N` are pairwise distinct. -/
theorem fullLabels_sorted_nodup (N : Nat) (hN : 1≤N) :
    ((SectionD.SourceReferenceSplice.fullLabels N).map Con.sortLabel).Nodup := by
  unfold SectionD.SourceReferenceSplice.fullLabels
  rw [SectionD.SourceReferenceSplice.splice_map]
  apply ((splice_perm _ _).nodup_iff).mpr
  rw [fixed_sorted_eq,List.nodup_append]
  obtain ⟨hinv,hnd⟩ := source_rows N 2 285 (by omega) (by omega)
  refine ⟨hnd,nodup_map_of_inj _ _ ?_ base_nodup,?_⟩
  · intro s t h
    unfold mapFL at h
    simp only [FacetLabel.mk.injEq] at h
    have i := SectionC.FixedGuardConstruction.sourceShift_injective N
    obtain ⟨h1,h2,h3⟩ := h
    cases s; cases t
    simp only [FacetLabel.mk.injEq]
    exact ⟨i h1,i h2,i h3⟩
  · intro a ha b hb
    have hc := (hinv a ha).2
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hb
    intro e
    rw [e] at hc
    unfold mapFL SectionC.FixedGuardConstruction.sourceShift at hc
    simp only at hc
    split at hc <;> omega

theorem srcN_pos (x : Interface.W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    1≤Interface.srcN x := by
  rw [Interface.srcN_of_parse hx]
  exact SectionH.CountingExterior.ExteriorCount.nSrc_pos x src hx

/-- (D) on valid words, in the form of `theoremV_of_rows`. -/
theorem distinct_faces : ∀ x src, BinarySource.parse x=some src →
    ((SectionD.SourceReferenceSplice.fullLabels (Interface.srcN x)).map Con.sortLabel).Nodup :=
  fun x src hx => fullLabels_sorted_nodup _ (srcN_pos x src hx)

end ConvexUnfolding.SectionI.Val
