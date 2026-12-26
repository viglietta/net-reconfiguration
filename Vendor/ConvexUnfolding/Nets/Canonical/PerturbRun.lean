module

public import ConvexUnfolding.Nets.Canonical.PerturbAlgebra
public import ConvexUnfolding.Nets.Tables.FieldCertificate
public import ConvexUnfolding.Nets.Tables.FieldDomainRun

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# A linear error bound for the actual exterior propagation

The invariant compares the actual mutable field list with any exact local
baseline certificate. Each stack pop adds at most one local error budget.
The fixed run therefore costs 1798 times that budget.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical.Perturb

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ.Registered

def fieldsWithin (F : Nat → Rat × Q2) (M : Rat)
    (fs : List (Option (Rat × Q2))) : Prop :=
  ∀ q v, fs.getD q none=some v → coefficientDistance v (F q)≤M

def stateWithin (F : Nat → Rat × Q2) (M : Rat) (st : PSt) : Prop :=
  st.1.length=1797 ∧ fieldsWithin F M st.1 ∧
    ∀ g, g∈st.2 → (st.1.getD g none).isSome

theorem stateWithin_mono (F : Nat → Rat × Q2) (M K : Rat) (h : M≤K)
    (st : PSt) (hs : stateWithin F M st) : stateWithin F K st :=
  ⟨hs.1,fun q v hv => Rat.le_trans (hs.2.1 q v hv) h,hs.2.2⟩

theorem within_step (F : Nat → Rat × Q2) (M : Rat) (uf : Q2 → Q2)
    (cs : Nat → Q2 → Q2) (lp : Nat → Q2) (st : PSt) (hs : stateWithin F M st)
    (gab : Nat × Nat × Nat) (hg : gab.1<1797)
    (hn : coefficientDistance (newField uf cs lp gab) (F gab.1)≤M) :
    stateWithin F M (stepWith uf cs lp st gab) := by
  rw [stepWith_cases]
  split
  · exact hs
  · refine ⟨by simp only [List.length_set]; exact hs.1,?_,?_⟩
    · intro q v hv
      rw [getD_set_opt] at hv
      split at hv
      · rename_i hq
        have he : newField uf cs lp gab=v := Option.some.inj hv
        rw [←he,←hq.1]
        exact hn
      · exact hs.2.1 q v hv
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · rw [getD_set_opt,ite_pos' _ _ ⟨rfl,by rw [hs.1]; exact hg⟩]
        rfl
      · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (hs.2.2 q hq)
        rw [getD_set_opt]
        split
        · rfl
        · rw [hv]
          rfl

theorem within_fold (F : Nat → Rat × Q2) (M : Rat) (uf : Q2 → Q2)
    (cs : Nat → Q2 → Q2) (lp : Nat → Q2) :
    ∀ (l : List (Nat × Nat × Nat)) (st : PSt), stateWithin F M st →
      (∀ gab, gab∈l → gab.1<1797 ∧ coefficientDistance (newField uf cs lp gab) (F gab.1)≤M) →
      stateWithin F M (l.foldl (stepWith uf cs lp) st)
  | [], _, hs, _ => hs
  | gab::l, st, hs, hl => by
    rw [List.foldl_cons]
    exact within_fold F M uf cs lp l _
      (within_step F M uf cs lp st hs gab (hl gab (by simp)).1 (hl gab (by simp)).2)
      (fun gab h => hl gab (by simp [h]))

theorem within_propStep (P : Nat → Q2) (H K : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (F : Nat → Rat × Q2) (E M : Rat) (hE : 0≤E)
    (hb : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797)
    (hc : ∀ f gab, gab∈adjOf sel f →
      newField (fieldAt P K N L f (F f)) (capS P K N L) (lP P N L) gab=F gab.1)
    (he : ∀ f gab, gab∈adjOf sel f →
      dot2 (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1))
        (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1))≠0)
    (hlocal : ∀ f gab, gab∈adjOf sel f →
      coefficientDistance (newField (capS P H N L f) (capS P H N L) (lP P N L) gab)
        (newField (capS P K N L f) (capS P K N L) (lP P N L) gab)≤E)
    (st : PSt) (hs : stateWithin F M st) :
    stateWithin F (M+E) (propStep P H N L sel st) := by
  cases hst : st.2 with
  | nil =>
    rw [propStep_nil P H N L sel st hst]
    exact stateWithin_mono F M (M+E) (by grind) st hs
  | cons f rest =>
    rw [propStep_cons P H N L sel st f rest hst]
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (hs.2.2 f (by rw [hst]; simp))
    rw [hv,Option.getD_some]
    apply within_fold F (M+E) _ _ _ (adjOf sel f) (st.1,rest)
    · apply stateWithin_mono F M (M+E) (by grind)
      exact ⟨hs.1,hs.2.1,fun g hg => hs.2.2 g (by rw [hst]; simp [hg])⟩
    · intro gab hg
      refine ⟨adjOf_lt sel hb f gab hg,?_⟩
      rw [←hc f gab hg]
      exact newField_additive_bound (capS P H N L) (capS P K N L) f v (F f)
        (lP P N L) gab M E (he f gab hg) (hs.2.1 f v hv) (hlocal f gab hg)

theorem within_iter (F : Nat → Rat × Q2) (g : PSt → PSt) (E : Rat)
    (hg : ∀ M st, stateWithin F M st → stateWithin F (M+E) (g st)) :
    ∀ (n : Nat) (M : Rat) (st : PSt), stateWithin F M st →
      stateWithin F (M+(n:Rat)*E) (iterN g n st)
  | 0, M, st, hs => by
    simpa only [iterN,show ((0:Nat):Rat)=0 from rfl,Rat.zero_mul,Rat.add_zero] using hs
  | n+1, M, st, hs => by
    rw [iterN]
    have hi := within_iter F g E hg n (M+E) (g st) (hg M st hs)
    have hh : M+E+(n:Rat)*E=M+((n+1:Nat):Rat)*E := by
      rw [Rat.natCast_add,show ((1:Nat):Rat)=1 from rfl]
      grind
    rw [hh] at hi
    exact hi

theorem within_init (F : Nat → Rat × Q2) (root : Nat)
    (hr : root<1797) (hF : F root=(0,(0,0))) :
    stateWithin F 0 ((List.replicate 1797 none).set root (some (0,(0,0))),[root]) := by
  have hs := fieldMatches_init F root hr hF
  refine ⟨hs.1,?_,hs.2.2⟩
  intro q v hv
  rw [hs.2.1 q v hv,coefficientDistance_self]
  exact Rat.le_refl

/-- A local strain error contributes at most once per stack pop. -/
theorem propagate_within (P : Nat → Q2) (H K : Nat → Rat) (N : Nat) (L : LayoutState)
    (sel : List (Nat × Nat × (Nat × Nat))) (F : Nat → Rat × Q2) (E : Rat) (hE : 0≤E)
    (hb : ∀ h, h∈sel → h.1<1797 ∧ h.2.1<1797)
    (hc : ∀ f gab, gab∈adjOf sel f →
      newField (fieldAt P K N L f (F f)) (capS P K N L) (lP P N L) gab=F gab.1)
    (he : ∀ f gab, gab∈adjOf sel f →
      dot2 (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1))
        (sub2 (lP P N L gab.2.2) (lP P N L gab.2.1))≠0)
    (hlocal : ∀ f gab, gab∈adjOf sel f →
      coefficientDistance (newField (capS P H N L f) (capS P H N L) (lP P N L) gab)
        (newField (capS P K N L f) (capS P K N L) (lP P N L) gab)≤E)
    (root : Nat) (hr : root<1797) (hF : F root=(0,(0,0)))
    (q : Nat) (v : Rat × Q2) (hv : (propagate P H N L sel root).getD q none=some v) :
    coefficientDistance v (F q)≤1798*E := by
  have hs := within_iter F (propStep P H N L sel) E
    (fun M st h => within_propStep P H K N L sel F E M hE hb hc he hlocal st h)
    1798 0 _ (within_init F root hr hF)
  have hh := hs.2.1 q v hv
  simpa only [Rat.zero_add,show ((1798:Nat):Rat)=1798 by decide +kernel] using hh

end ConvexUnfolding.SectionJ.Canonical.Perturb

#print axioms ConvexUnfolding.SectionJ.Canonical.Perturb.propagate_within
