module

public import ConvexUnfolding.Nets.Obstruction.ActualLinkDefect
public import ConvexUnfolding.Nets.Strong.HingeContact
public import ConvexUnfolding.Nets.TheoremT.Mirror

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Apex-only contact in either orientation of a genuine unfolded target fan

A shared spoke identifies consecutive vertices. Pairwise disjointness of
immediate hinge neighbours forces the same orientation all along the path.
One global reflection deals with the clockwise convention.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.DevelopedInterval

open ConvexUnfolding.BinaryTarget ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.AffineNormalization
open ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Val (LinkCycle)

theorem ccw_step (o a b c : Point Rat) (hd1 : Nondegenerate (⟨o,a,b⟩ : Triangle Rat))
    (hd2 : Nondegenerate (⟨o,b,c⟩ : Triangle Rat))
    (hi : InteriorsDisjoint (⟨o,a,b⟩ : Triangle Rat) ⟨o,b,c⟩) :
    0<orient o a b ↔ 0<orient o b c := by
  have dis := (disjoint_permute .acb .abc _ _).mpr hi
  have ne : Nondegenerate (⟨o,b,a⟩ : Triangle Rat) := by
    change orient o b a≠0
    change orient o a b≠0 at hd1
    unfold orient at *; grind
  have hop := disjoint_shared_edge_opposite o b a c ne hd2 dis
  have e : orient o a b= -orient o b a := by unfold orient; grind
  unfold Opposite at hop
  grind

theorem single_hull (s : Triangle Rat) (p : Point Rat) (h : ClosedContact.InHull s (fun j => decide (j=0)) p) : p=s.a := by
  obtain ⟨a,b,c,_,_,_,sum,pt,mark⟩ := h
  have eb : b=0 := mark 1 (by decide)
  have ec : c=0 := mark 2 (by decide)
  have ea : a=1 := by grind
  rw [pt,ea,eb,ec]
  unfold combination
  apply Prod.ext <;> dsimp only <;> grind

theorem apex_interior_impossible (s : Triangle Rat) (hd : Nondegenerate s) (h : Interior s s.a) : False := by
  obtain ⟨a,b,c,_,_,hc,hs,he⟩ := h
  have eq := orient_ab_combination s a b c hs
  rw [←he] at eq
  have zero : orient s.a s.b s.a=0 := by unfold orient; grind
  rw [zero] at eq
  rcases Rat.mul_eq_zero.mp eq.symm with h|h
  · grind
  · exact hd h

theorem contact (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (a : Nat) (cyc : List Nat) (hlink : LinkCycle (faceLabels data) a cyc) (s : Nat → Triangle Rat) (k : Nat)
    (hk : 3≤k) (hkl : k≤cyc.length) (hdev : ∀i, i<k → Develops (s i) (ActualLinkDefect.tri data a cyc i))
    (hnd : ∀i, i<k → Nondegenerate (s i)) (hgl : ∀i, i+1<k → (s i).a=(s (i+1)).a ∧ (s i).c=(s (i+1)).b)
    (hdis : ∀i, i+1<k → InteriorsDisjoint (s i) (s (i+1))) :
    (∀g : Fin 3 → Bool, g 0=true → ClosedContact.ContactGlued (s 0) (s (k-1)) g) ∧
      InteriorsDisjoint (s 0) (s (k-1)) := by
  let o := (s 0).a
  let A := fun i => if i=0 then (s 0).b else (s (i-1)).c
  have shapes (i : Nat) (hi : i<k) : s i=⟨o,A i,A (i+1)⟩ := by
    have sa : (s i).a=o := by
      induction i with
      | zero => rfl
      | succ i ih => exact (hgl i hi).1.symm.trans (ih (by omega))
    have sb : (s i).b=A i := by
      cases i with
      | zero => rfl
      | succ i => exact (hgl i hi).2.symm
    calc
      s i=⟨(s i).a,(s i).b,(s i).c⟩ := rfl
      _=_ := by rw [sa,sb]; rfl
  have side (i : Nat) (hi : i<k) : (0<orient o (A i) (A (i+1))) ↔ (0<orient o (A 0) (A 1)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h1 := hnd i (by omega)
      have h2 := hnd (i+1) hi
      have hd := hdis i hi
      rw [shapes i (by omega)] at h1 hd
      rw [shapes (i+1) hi] at h2 hd
      exact (ccw_step _ _ _ _ h1 h2 hd).symm.trans (ih (by omega))
  have ans (g : Fin 3 → Bool) (hg : g 0=true) : ClosedContact.ContactGlued (s 0) (s (k-1)) g := by
    have first := shapes 0 (by omega)
    have last := shapes (k-1) (by omega)
    by_cases h : 0<orient o (A 0) (A 1)
    · have hh (i : Nat) (hi : i<k) : Develops (⟨o,A i,A (i+1)⟩ : Triangle Rat) (ActualLinkDefect.tri data a cyc i) ∧
          0<orient o (A i) (A (i+1)) := ⟨shapes i hi ▸ hdev i hi,(side i hi).mpr h⟩
      rw [first,last,show k-1+1=k by omega]
      exact ActualLinkDefect.interval_contact data m hm a cyc hlink o A k hkl hh 1 k (by decide) (by omega) (by omega) g hg
    · apply (ClosedContact.contact_map mirrorPt mirror_preserves mirror_injective _ _ _).mp
      have hh (i : Nat) (hi : i<k) :
          Develops (⟨mirrorPt o,mirrorPt (A i),mirrorPt (A (i+1))⟩ : Triangle Rat) (ActualLinkDefect.tri data a cyc i) ∧
            0<orient (mirrorPt o) (mirrorPt (A i)) (mirrorPt (A (i+1))) := by
        have dx := develops_mirror _ _ (hdev i hi)
        rw [shapes i hi] at dx
        refine ⟨dx,?_⟩
        rw [orient_mirror]
        have neg : ¬0<orient o (A i) (A (i+1)) := fun v => h ((side i hi).mp v)
        have nd := hnd i hi
        rw [shapes i hi] at nd
        change orient o (A i) (A (i+1))≠0 at nd
        grind
      rw [first,last,show k-1+1=k by omega]
      exact ActualLinkDefect.interval_contact data m hm a cyc hlink (mirrorPt o) (fun i => mirrorPt (A i)) k hkl hh
        1 k (by decide) (by omega) (by omega) g hg
  refine ⟨ans,?_⟩
  intro p h
  have mark := ans (fun j => decide (j=0)) (by decide) p (interior_closed _ _ h.1) (interior_closed _ _ h.2)
  have e := single_hull _ _ mark
  exact apex_interior_impossible _ (hnd 0 (by omega)) (e ▸ h.1)

end ConvexUnfolding.SectionJ.DevelopedInterval

#print axioms ConvexUnfolding.SectionJ.DevelopedInterval.contact
