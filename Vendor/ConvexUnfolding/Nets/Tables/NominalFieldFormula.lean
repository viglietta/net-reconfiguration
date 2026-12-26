module

public import ConvexUnfolding.Nets.Tables.ComponentSelection

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The actual nominal field from canonical slot recurrences

The source phase correction is retained exactly. This result concerns the
nominal exterior field; it does not identify the full actual source phase.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

theorem fieldWith_at_selected (lp : Nat → Q2)
    (prop : Nat → List (Option (Rat × Q2))) (ph : List (Rat × Q2))
    (cs : Nat → Q2 → Q2) (q c : Nat) (hc : c<3) (ff : Rat × Q2)
    (hfind : [0,1,2].find? (fun i => ((prop (canonicalRoot i)).getD q none).isSome)=some c)
    (hff : (prop (canonicalRoot c)).getD q none=some ff) :
    fieldWith lp prop ph cs q=some
      (ff.1+(ph.getD c (0,(0,0))).1,
        add2 ff.2 (sub2 (ph.getD c (0,(0,0))).2 (cs (canonicalRoot c) (lp c)))) := by
  let bridges : List Nat := [0,1,2].map canonicalRoot
  let comps := [0,1,2].map (fun i => prop (bridges.getD i 0))
  have hb : ∀ i, i<3 → bridges.getD i 0=canonicalRoot i :=
    fun i hi => three_map_getD canonicalRoot 0 i hi
  have hp : ∀ i, i<3 → comps.getD i []=prop (canonicalRoot i) := by
    intro i hi
    rw [three_map_getD (fun i => prop (bridges.getD i 0)) [] i hi,hb i hi]
  have hpick : [0,1,2].find? (fun i => ((comps.getD i []).getD q none).isSome)=some c := by
    calc
      _ = [0,1,2].find? (fun i => ((prop (canonicalRoot i)).getD q none).isSome) := by
        apply find?_congr_mem
        intro i hi
        have hh : i=0 ∨ i=1 ∨ i=2 := by
          simpa only [List.mem_cons,List.not_mem_nil,or_false] using hi
        rw [hp i (by omega)]
      _ = some c := hfind
  unfold fieldWith
  change ([0,1,2].find? (fun i => ((comps.getD i []).getD q none).isSome)).map
    (fun i =>
      let fl := ((comps.getD i []).getD q none).getD (0,(0,0))
      let phi := ph.getD i (0,(0,0))
      let root := bridges.getD i 0
      let off := sub2 phi.2 (cs root (lp i))
      (fl.1+phi.1,add2 fl.2 off))=_
  rw [hpick]
  simp only [Option.map_some]
  rw [hp c hc,hff,hb c hc]
  rfl

theorem lP_port (P : Nat → Q2) (N : Nat) (L : LayoutState) (c : Nat) (hc : c<3) :
    lP P N L c=P c := by
  have h : c<901+N := by omega
  simp only [lP,lpt,h,ite_true]

theorem sourcePhases_congr (P Q : Nat → Q2) (h : ∀ c, c<3 → P c=Q c)
    (s0 st m0x m0y mtx mty : Rat) :
    sourcePhases P s0 st m0x m0y mtx mty=sourcePhases Q s0 st m0x m0y mtx mty := by
  unfold sourcePhases bary
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide)]

theorem canonicalPhase_actual (nu : Rat) (O : Q2) (c : Nat) :
    (sourcePhases (lP footP 1 (layoutOf footP 1 e0))
      nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)).getD c (0,(0,0))=
        canonicalPhase nu O c := by
  rw [sourcePhases_congr _ footP (lP_port footP 1 (layoutOf footP 1 e0))]
  rfl

theorem canonical_fieldOf_slots (F : Nat → Nat → Rat × Q2) (t : Nat → Rat)
    (nu : Rat) (O : Q2)
    (hroot : ∀ c, c<3 → ∀ s, s<9 → F s (canonicalRoot c)=(0,(0,0)))
    (hrec : ∀ f gab,
      gab∈adjOf (selectedHinges 1 e0 (layoutOf footP 1 e0)) f →
      ∀ s, s<9 → newField (slotValue (canonicalCapSlot s) (F s) f) (canonicalCapSlot s)
        (lP footP 1 (layoutOf footP 1 e0)) gab=F s gab.1)
    (q : Nat) (hq : q<1797) :
    fieldOf footP (baseHeight 1 t) nu O 1 e0 q=some
      ((weightedField F t q).1+(canonicalPhase nu O (canonicalComponent q)).1,
        add2 (weightedField F t q).2
          (sub2 (canonicalPhase nu O (canonicalComponent q)).2
            (capS footP (baseHeight 1 t) 1 (layoutOf footP 1 e0)
              (canonicalRoot (canonicalComponent q)) (footP (canonicalComponent q))))) := by
  have hc := canonicalComponent_lt q
  have hs := (canonical_propagate_isSome_iff footP (baseHeight 1 t) 1 (layoutOf footP 1 e0)
    (canonicalComponent q) hc q hq).mpr rfl
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
  have he := canonical_propagate_from_slots F t (canonicalRoot (canonicalComponent q))
    (canonicalRoot_lt _ hc) (hroot _ hc) hrec q v hv
  subst he
  unfold fieldOf
  rw [fieldWith_at_selected _ _ _ _ q (canonicalComponent q) hc (weightedField F t q)
    (canonical_component_find footP (baseHeight 1 t) 1 (layoutOf footP 1 e0) q hq) hv,
    canonicalPhase_actual nu O (canonicalComponent q),lP_port footP 1 _ _ hc]

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.canonical_fieldOf_slots
