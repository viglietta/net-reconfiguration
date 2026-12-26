module

public import ConvexUnfolding.Nets.Tables.SlotEdgeLabels
public import ConvexUnfolding.Nets.Tables.NominalSlotMeaning

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Local certificate edges cover the unchanged canonical propagation

This connects finite local checks to every adjacency of actual selectedHinges.
The final aggregation module supplies the three finite Boolean premises.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.HGT
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open CanonicalData

theorem canonicalPoint_label (f : Nat) (hf : f<1797) (k : Nat) (hk : k<3) :
    lP footP 1 (layoutOf footP 1 e0) (corner (Canonical.codeFace f) k)=canonicalPoint f k := by
  have h := canonicalPoint_actual f (⟨k,hk⟩:Fin 3)
  rw [canonicalFace_actual footP f hf] at h
  exact h.symm

theorem canonicalSlotNext_transfer (F : Nat → Rat × Q2) (s f g a b ka kb : Nat)
    (hf : f<1797) (hka : ka<3) (hkb : kb<3)
    (ha : a=corner (Canonical.codeFace f) ka) (hb : b=corner (Canonical.codeFace f) kb)
    (hn : canonicalSlotNext s f g ka kb (F f)=F g) :
    newField (slotValue (canonicalCapSlot s) F f) (canonicalCapSlot s)
      (lP footP 1 (layoutOf footP 1 e0)) (g,a,b)=F g := by
  have hpa : lP footP 1 (layoutOf footP 1 e0) a=canonicalPoint f ka := by
    rw [ha]
    exact canonicalPoint_label f hf ka hka
  have hpb : lP footP 1 (layoutOf footP 1 e0) b=canonicalPoint f kb := by
    rw [hb]
    exact canonicalPoint_label f hf kb hkb
  calc
    _ = newField (slotValue (canonicalCapSlot s) F f) (canonicalCapSlot s)
      (fun k => if k=0 then canonicalPoint f ka else canonicalPoint f kb) (g,0,1) :=
        newField_two_points _ _ _ _ _ _ _ _ hpa hpb
    _ = canonicalSlotNext s f g ka kb (F f) := rfl
    _ = F g := hn

theorem candidate_edge_recurrences (i : Nat) (hg : CandidateEdgeGeometry i)
    (s : Nat) (hc : candidateSlotEdgeCheck s i=true) :
    let c := edgeCode i
    let ab := canonicalHingeLab (edgeIndex c)
    newField (slotValue (canonicalCapSlot s) (candidateField s) (edgeF c)) (canonicalCapSlot s)
      (lP footP 1 (layoutOf footP 1 e0)) (edgeG c,ab.1,ab.2)=candidateField s (edgeG c) ∧
    newField (slotValue (canonicalCapSlot s) (candidateField s) (edgeG c)) (canonicalCapSlot s)
      (lP footP 1 (layoutOf footP 1 e0)) (edgeF c,ab.1,ab.2)=candidateField s (edgeF c) := by
  rcases hg with ⟨_,hf,hg,hfa,hfb,hga,hgb,_,habf,habg⟩
  have hs := canonicalSlotCheck_sound s (edgeF (edgeCode i)) (edgeG (edgeCode i))
    (edgeFA (edgeCode i)) (edgeFB (edgeCode i)) (edgeGA (edgeCode i)) (edgeGB (edgeCode i))
    (candidateField s (edgeF (edgeCode i))) (candidateField s (edgeG (edgeCode i))) hc
  constructor
  · exact canonicalSlotNext_transfer (candidateField s) s _ _ _ _ _ _ hf hfa hfb
      (congrArg Prod.fst habf) (congrArg Prod.snd habf) hs.2.2.1
  · exact canonicalSlotNext_transfer (candidateField s) s _ _ _ _ _ _ hg hga hgb
      (congrArg Prod.fst habg) (congrArg Prod.snd habg) hs.2.2.2

theorem candidate_hinge_recurrences
    (hcover : ∀ x, x<2697 → candidateCoverCheck x=true)
    (hgeometry : ∀ i, i<1794 → candidateGeometryCheck i=true)
    (hslots : ∀ i, i<1794 → ∀ s, s<9 → candidateSlotEdgeCheck s i=true)
    (h : Nat × Nat × (Nat × Nat)) (hm : h∈selectedHinges 1 e0 (layoutOf footP 1 e0))
    (s : Nat) (hs : s<9) :
    newField (slotValue (canonicalCapSlot s) (candidateField s) h.1) (canonicalCapSlot s)
      (lP footP 1 (layoutOf footP 1 e0)) (h.2.1,h.2.2.1,h.2.2.2)=candidateField s h.2.1 ∧
    newField (slotValue (canonicalCapSlot s) (candidateField s) h.2.1) (canonicalCapSlot s)
      (lP footP 1 (layoutOf footP 1 e0)) (h.1,h.2.2.1,h.2.2.2)=candidateField s h.1 := by
  obtain ⟨x,hx,hb,hn,rfl⟩ := mem_selectedHinges 1 e0 _ h hm
  obtain ⟨hi,he⟩ := candidateCover_sound x hx hb hn (hcover x hx)
  have hg := candidateGeometry_sound _ (hgeometry _ hi)
  have hip : I0 x=(edgeF (edgeCode (candidatePosition x)),edgeG (edgeCode (candidatePosition x))) := by
    exact (congrArg I0 he).symm.trans hg.2.2.2.2.2.2.2.1
  have hc := candidate_edge_recurrences _ hg s (hslots _ hi s hs)
  dsimp only at hc
  rw [he] at hc
  rw [canonicalHingeLab_actual footP x,hip]
  exact hc

theorem candidate_actual_recurrences
    (hcover : ∀ x, x<2697 → candidateCoverCheck x=true)
    (hgeometry : ∀ i, i<1794 → candidateGeometryCheck i=true)
    (hslots : ∀ i, i<1794 → ∀ s, s<9 → candidateSlotEdgeCheck s i=true) :
    ∀ f gab, gab∈adjOf (selectedHinges 1 e0 (layoutOf footP 1 e0)) f → ∀ s, s<9 →
      newField (slotValue (canonicalCapSlot s) (candidateField s) f) (canonicalCapSlot s)
        (lP footP 1 (layoutOf footP 1 e0)) gab=candidateField s gab.1 := by
  intro f ⟨g,a,b⟩ hm s hs
  obtain ⟨h,hh,he,hor⟩ := mem_adjOf _ f g a b hm
  have hn := candidate_hinge_recurrences hcover hgeometry hslots h hh s hs
  have ha : h.2.2.1=a := congrArg Prod.fst he
  have hb : h.2.2.2=b := congrArg Prod.snd he
  rcases hor with ⟨hf,hg⟩|⟨hf,hg⟩
  · simpa only [hf,hg,ha,hb] using hn.1
  · simpa only [hf,hg,ha,hb] using hn.2

theorem canonical_root_values : canonicalRoot 0=140 ∧ canonicalRoot 1=281 ∧ canonicalRoot 2=286 := by
  decide +kernel

theorem candidate_actual_roots (c : Nat) (hc : c<3) (s : Nat) (hs : s<9) :
    candidateField s (canonicalRoot c)=(0,(0,0)) := by
  have hr := List.all_eq_true.mp candidate_roots s (List.mem_range.mpr hs)
  have hm : canonicalRoot c∈[140,281,286] := by
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl
    · rw [canonical_root_values.1]
      simp
    · rw [canonical_root_values.2.1]
      simp
    · rw [canonical_root_values.2.2]
      simp
  have he := List.all_eq_true.mp hr _ hm
  exact of_decide_eq_true he

theorem candidate_valueOf_slots
    (hcover : ∀ x, x<2697 → candidateCoverCheck x=true)
    (hgeometry : ∀ i, i<1794 → candidateGeometryCheck i=true)
    (hslots : ∀ i, i<1794 → ∀ s, s<9 → candidateSlotEdgeCheck s i=true)
    (t : Nat → Rat) (nu : Rat) (O : Q2) (q : Nat) (hq : q<1797) (k : Fin 3) :
    valueOf footP (baseHeight 1 t) nu O 1 e0 q k.val=
      sumPoint 9 (fun s => scale2 (slotWeight t s)
        (canonicalNominalSlot candidateField nu O s q k.val)) :=
  canonical_valueOf_slots candidateField t nu O candidate_actual_roots
    (candidate_actual_recurrences hcover hgeometry hslots) q hq k

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.candidate_actual_recurrences
#print axioms ConvexUnfolding.SectionJ.Registered.candidate_valueOf_slots
