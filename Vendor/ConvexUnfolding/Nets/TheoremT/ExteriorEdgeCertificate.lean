module

public import ConvexUnfolding.Nets.TheoremT.ExteriorStrictCertificate
public import ConvexUnfolding.Development.RationalTreeDevelopment

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strict separation from two positive contact rows at a shared full edge
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.H2W ConvexUnfolding.SectionI.Fib.FwdB

def unitAt (k : Fin 3) : Wt := if k.val=0 then e0 else if k.val=1 then e1 else e2

theorem unitAt_mem (k : Fin 3) : unitAt k∈U3 := by
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> decide

theorem unitAt_carry (q : Triangle Rat) (k : Fin 3) : carry q (unitAt k)=corner q k := by
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact carry_e0 _
  · exact carry_e1 _
  · exact carry_e2 _

theorem unitAt_field (V : Nat → Fin 3 → Point Rat) (f : Nat) (k : Fin 3) :
    carry (cornerTri V f) (unitAt k)=V f k := by
  rw [unitAt_carry]
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> rfl

theorem unitAt_surj (w : Wt) (hw : w∈U3) : ∃ k : Fin 3, w=unitAt k := by
  simp only [U3,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

theorem zero_edge_corner (t : Triangle Rat) (ht : Counterclockwise t) (i j k : Fin 3)
    (hij : i≠j) (h : orient (corner t i) (corner t j) (corner t k)=0) : k=i ∨ k=j := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (hij rfl) | skip
  all_goals unfold Counterclockwise orient at ht
  all_goals dsimp [corner,orient] at h
  all_goals grind

theorem endpoint_row (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (f g : Nat)
    (i j k l : Fin 3) (hp : corner (q g) k=corner (q f) l) (hl : l=i ∨ l=j) :
    D1val q V f g (unitAt i) (unitAt j) (unitAt k)=
      det (sub (corner (q f) j) (corner (q f) i)) (sub (V g k) (V f l)) := by
  unfold D1val
  rw [unitAt_field,unitAt_field,unitAt_field,unitAt_carry,unitAt_carry,unitAt_carry,hp]
  rcases hl with rfl|rfl <;> unfold det sub <;> grind

theorem full_edge_certificate (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Wt → Prop) (ds dr : Rat) (S : Point Rat → Prop) (hgap : TripleReserve S ds)
    (hAdm : ∀w∈U3, Adm w) (f g : Nat) (i j k l : Fin 3) (hkl : k≠l)
    (pA : corner (q g) k=corner (q f) i) (pB : corner (q g) l=corner (q f) j)
    (ht : Counterclockwise (q g)) (s : Rat) (hsg : s=1 ∨ s= -1)
    (hmem : ∀ h, h=f ∨ h=g → ∀ u : Fin 3, S (corner (q h) u))
    (ho : ∀ u : Fin 3, s*orient (corner (q f) i) (corner (q f) j) (corner (q f) u)≤0)
    (hi : ∀ u : Fin 3, 0≤s*orient (corner (q f) i) (corner (q f) j) (corner (q g) u))
    (ha : dr≤s*det (sub (corner (q f) j) (corner (q f) i)) (sub (V g k) (V f i)))
    (hb : dr≤s*det (sub (corner (q f) j) (corner (q f) i)) (sub (V g l) (V f j))) :
    CertAny q V Adm f g ds dr := by
  refine ⟨unitAt i,unitAt j,s,bary_U3 _ (unitAt_mem i),bary_U3 _ (unitAt_mem j),
    hAdm _ (unitAt_mem i),hAdm _ (unitAt_mem j),hsg,?_,?_⟩
  · intro w hw
    obtain ⟨u,rfl⟩ := unitAt_surj w hw
    let A := corner (q f) i
    let B := corner (q f) j
    let Z := corner (q g) u
    have he : Dval q f g (unitAt i) (unitAt j) (unitAt u)=orient A B Z := by
      rw [dval_orient,unitAt_carry,unitAt_carry,unitAt_carry]
    by_cases hz : orient A B Z=0
    · refine Or.inr ⟨he.trans hz,?_⟩
      have hu := zero_edge_corner (q g) ht k l u hkl (by rw [pA,pB]; exact hz)
      rcases hu with hu|hu
      · subst u; rw [endpoint_row q V f g i j k i pA (Or.inl rfl)]; exact ha
      · subst u; rw [endpoint_row q V f g i j l j pB (Or.inr rfl)]; exact hb
    · apply Or.inl
      rw [he]
      have hh := hi u
      change 0≤s*orient A B Z at hh
      rcases hsg with rfl|rfl
      · rw [Rat.one_mul] at hh ⊢
        exact hgap A B Z (hmem _ (Or.inl rfl) _) (hmem _ (Or.inl rfl) _) (hmem _ (Or.inr rfl) _) (by grind)
      · have he : orient B A Z= -1*orient A B Z := by unfold orient; grind
        rw [←he] at hh ⊢
        exact hgap B A Z (hmem _ (Or.inl rfl) _) (hmem _ (Or.inl rfl) _) (hmem _ (Or.inr rfl) _) (by grind)
  · intro w hw
    obtain ⟨u,rfl⟩ := unitAt_surj w hw
    rw [dval_orient,unitAt_carry,unitAt_carry,unitAt_carry]
    exact ho u

#print axioms full_edge_certificate
end ConvexUnfolding.SectionK.ExteriorSAT
