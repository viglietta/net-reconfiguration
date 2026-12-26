module

public import ConvexUnfolding.Nets.Tables.SlotCore

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Separate-quadratic propagation and nominal rows

The literal propagation has parameter-independent control flow. Its fields,
the selected nominal values and all rows preserve constant/linear/square slots
whenever each local strain has that form. No concrete field is evaluated here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh (I0 portIdx)

def SepUni (fam : (Nat → Rat) → PSt) : Prop :=
  (∀ t, (fam t).2=(fam reliefZero).2) ∧
  (∀ t, (fam t).1.length=(fam reliefZero).1.length) ∧
  (∀ t g, ((fam t).1.getD g none).isSome=((fam reliefZero).1.getD g none).isSome) ∧
  (∀ g, SeparateQuadF (fun t => ((fam t).1.getD g none).getD (0,(0,0))))

theorem sepUni_const (st : PSt) : SepUni (fun _ => st) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => separateQuadF_const _⟩

theorem sepUni_step (uf : (Nat → Rat) → Q2 → Q2)
    (cs : (Nat → Rat) → Nat → Q2 → Q2) (lp : Nat → Q2)
    (hu : ∀ p, SeparateQuad2 (fun t => uf t p))
    (hc : ∀ q p, SeparateQuad2 (fun t => cs t q p))
    (acc : (Nat → Rat) → PSt) (hA : SepUni acc) (gab : Nat × Nat × Nat) :
    SepUni (fun t => stepWith (uf t) (cs t) lp (acc t) gab) := by
  obtain ⟨h1,h2,h3,h4⟩ := hA
  simp only [stepWith_cases]
  by_cases hc0 : ((acc reliefZero).1.getD gab.1 none).isSome
  · have e : ∀ t, ((acc t).1.getD gab.1 none).isSome=true := fun t => by rw [h3]; exact hc0
    simp only [e,↓reduceIte]
    exact ⟨h1,h2,h3,h4⟩
  · have e : ∀ t, ((acc t).1.getD gab.1 none).isSome=false := fun t => by rw [h3]; simpa using hc0
    simp only [e,Bool.false_eq_true,↓reduceIte]
    refine ⟨fun t => by simp only []; rw [h1],fun t => by simp only [List.length_set]; exact h2 t,?_,?_⟩
    · intro t g
      simp only [getD_set_opt,h2 t]
      split <;> simp_all
    · intro g
      have hq := newField_separateQuad uf cs lp gab hu hc
      by_cases hg : gab.1=g ∧ g<(acc reliefZero).1.length
      · have e2 : ∀ t, ((acc t).1.set gab.1 (some (newField (uf t) (cs t) lp gab))).getD g none=
            some (newField (uf t) (cs t) lp gab) := fun t => by
          rw [getD_set_opt,h2 t,ite_pos' _ _ hg]
        simp only [e2,Option.getD_some]
        exact hq
      · have e2 : ∀ t, ((acc t).1.set gab.1 (some (newField (uf t) (cs t) lp gab))).getD g none=
            (acc t).1.getD g none := fun t => by
          rw [getD_set_opt,h2 t,ite_neg' _ _ hg]
        simp only [e2]
        exact h4 g

theorem sepUni_fold (uf : (Nat → Rat) → Q2 → Q2)
    (cs : (Nat → Rat) → Nat → Q2 → Q2) (lp : Nat → Q2)
    (hu : ∀ p, SeparateQuad2 (fun t => uf t p))
    (hc : ∀ q p, SeparateQuad2 (fun t => cs t q p)) :
    ∀ (l : List (Nat × Nat × Nat)) (acc : (Nat → Rat) → PSt), SepUni acc →
      SepUni (fun t => l.foldl (stepWith (uf t) (cs t) lp) (acc t))
  | [], _, hA => hA
  | gab::l, acc, hA => by
    simp only [List.foldl_cons]
    exact sepUni_fold uf cs lp hu hc l _ (sepUni_step uf cs lp hu hc acc hA gab)

section PropFam
variable (P : Nat → Q2) (N : Nat) (L : LayoutState)
variable (H : (Nat → Rat) → Nat → Rat)
variable (hc : ∀ q p, SeparateQuad2 (fun t => capS P (H t) N L q p))
variable (sel : List (Nat × Nat × (Nat × Nat)))

include hc in
theorem sepUni_propStep (st : (Nat → Rat) → PSt) (hS : SepUni st) :
    SepUni (fun t => propStep P (H t) N L sel (st t)) := by
  obtain ⟨h1,h2,h3,h4⟩ := hS
  cases hs : (st reliefZero).2 with
  | nil =>
    have e : ∀ t, propStep P (H t) N L sel (st t)=st t := fun t =>
      propStep_nil P (H t) N L sel (st t) (by rw [h1,hs])
    simp only [e]
    exact ⟨h1,h2,h3,h4⟩
  | cons f rest =>
    have e : ∀ t, propStep P (H t) N L sel (st t)=(adjOf sel f).foldl
        (stepWith (fieldAt P (H t) N L f (((st t).1.getD f none).getD (0,(0,0))))
          (capS P (H t) N L) (lP P N L)) ((st t).1,rest) :=
      fun t => propStep_cons P (H t) N L sel (st t) f rest (by rw [h1,hs])
    simp only [e]
    exact sepUni_fold
      (fun t => fieldAt P (H t) N L f (((st t).1.getD f none).getD (0,(0,0))))
      (fun t => capS P (H t) N L) (lP P N L)
      (fun p => fieldAt_separateQuad P N L H hc f _ (h4 f) p) hc (adjOf sel f)
      (fun t => ((st t).1,rest)) ⟨fun t => rfl,h2,h3,h4⟩

include hc in
theorem sepUni_iterN : ∀ (k : Nat) (st : (Nat → Rat) → PSt), SepUni st →
    SepUni (fun t => iterN (propStep P (H t) N L sel) k (st t))
  | 0, _, hS => hS
  | k+1, st, hS => sepUni_iterN k _ (sepUni_propStep P N L H hc sel st hS)

include hc in
theorem propagate_separateQuad (root : Nat) :
    (∀ t g, ((propagate P (H t) N L sel root).getD g none).isSome=
      ((propagate P (H reliefZero) N L sel root).getD g none).isSome) ∧
    ∀ g, SeparateQuadF (fun t => ((propagate P (H t) N L sel root).getD g none).getD (0,(0,0))) := by
  have hu := sepUni_iterN P N L H hc sel 1798 _
    (sepUni_const (((List.replicate 1797 none).set root (some (0,(0,0)))),[root]))
  exact ⟨hu.2.2.1,hu.2.2.2⟩

end PropFam

theorem nvWith_separateQuad (lp : Nat → Q2)
    (prop : (Nat → Rat) → Nat → List (Option (Rat × Q2))) (ph : List (Rat × Q2))
    (cs : (Nat → Rat) → Nat → Q2 → Q2)
    (fa : (Nat → Rat) → Nat → Rat × Q2 → Q2 → Q2) (L : LayoutState) (q k : Nat)
    (hpat : ∀ t r g, ((prop t r).getD g none).isSome=((prop reliefZero r).getD g none).isSome)
    (hprop : ∀ r g, SeparateQuadF (fun t => ((prop t r).getD g none).getD (0,(0,0))))
    (hcs : ∀ q p, SeparateQuad2 (fun t => cs t q p))
    (hfa : ∀ q (fld : (Nat → Rat) → Rat × Q2) p,
      SeparateQuadF fld → SeparateQuad2 (fun t => fa t q (fld t) p)) :
    SeparateQuad2 (fun t => nvWith lp (prop t) ph (cs t) (fa t) L q k) := by
  unfold nvWith
  dsimp only
  apply hfa
  have hp : ∀ t,
      (fun i => ((([0,1,2].map (fun i => prop t
        (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0))).getD i []).getD q none).isSome)=
      (fun i => ((([0,1,2].map (fun i => prop reliefZero
        (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0))).getD i []).getD q none).isSome) := by
    intro t
    funext i
    rw [getD_map_list,getD_map_list]
    cases ([0,1,2] : List Nat)[i]? with
    | none => rfl
    | some r => exact hpat t _ q
  simp only [hp]
  generalize ([0,1,2] : List Nat).find? _=o
  cases o with
  | none => exact separateQuadF_const _
  | some i =>
    simp only [Option.map_some,Option.getD_some]
    have hfl : SeparateQuadF (fun t => ((([0,1,2].map (fun i => prop t
        (([0,1,2].map (fun c => (I0 (portIdx c)).1)).getD i 0))).getD i []).getD q none).getD (0,(0,0))) := by
      simp only [getD_map_list]
      cases ([0,1,2] : List Nat)[i]? with
      | none => exact separateQuadF_const _
      | some r => exact hprop _ q
    exact ⟨separateQuad_add hfl.1 (separateQuad_const _),
      separateQuad2_add hfl.2 (separateQuad2_sub (separateQuad2_const _) (hcs _ _))⟩

/-- The actual nominal corner pipeline preserves eleven scalar slots. -/
theorem nominalValue_separateQuad (P : Nat → Q2) (H : (Nat → Rat) → Nat → Rat)
    (nu : Rat) (O : Q2) (N : Nat) (e : List Bool)
    (hc : ∀ q p, SeparateQuad2 (fun t => capS P (H t) N (layoutOf P N e) q p)) (q k : Nat) :
    SeparateQuad2 (fun t => nominalValue P (H t) nu O N e q k) := by
  simp only [nominalValue_eq]
  exact nvWith_separateQuad _
    (fun t => propagate P (H t) N (layoutOf P N e) (selectedHinges N e (layoutOf P N e))) _
    (fun t => capS P (H t) N (layoutOf P N e))
    (fun t => fieldAt P (H t) N (layoutOf P N e)) _ q k
    (fun t r g => (propagate_separateQuad P N _ H hc _ r).1 t g)
    (fun r g => (propagate_separateQuad P N _ H hc _ r).2 g) hc
    (fun q fld p hf => fieldAt_separateQuad P N _ H hc q fld hf p)

theorem rowValue_separateQuad (P : Nat → Q2) (H : (Nat → Rat) → Nat → Rat)
    (nu : Rat) (O : Q2) (N : Nat) (e : List Bool)
    (hc : ∀ q p, SeparateQuad2 (fun t => capS P (H t) N (layoutOf P N e) q p))
    (f g : Nat) (r : Row) :
    SeparateQuad (fun t => rowValue P (H t) nu O N e f g r) :=
  separateQuad_det r.2.2 (separateQuad2_sub
    (nominalValue_separateQuad P H nu O N e hc g r.2.1)
    (nominalValue_separateQuad P H nu O N e hc f r.1))

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.propagate_separateQuad
#print axioms ConvexUnfolding.SectionJ.Registered.nominalValue_separateQuad
#print axioms ConvexUnfolding.SectionJ.Registered.rowValue_separateQuad
