module

public import ConvexUnfolding.Nets.TheoremT.ExteriorClosedSAT
public import ConvexUnfolding.Nets.Fibers.FwdUb

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A strict edge certificate for every pair of closed-disjoint reference faces

The reserve is required only at the literal corner triples of the two
faces. Every separating witness uses unit barycentric weights.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT
open Lean.Grind Std ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.FwdB
open ConvexUnfolding.SectionI.Fib.H2W

def TripleReserve (S : Point Rat → Prop) (d : Rat) : Prop :=
  ∀ u v z, S u → S v → S z → 0<orient u v z → d≤orient u v z

theorem cert_edge (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Wt → Prop) (ds dr : Rat) (S : Point Rat → Prop) (hgap : TripleReserve S ds)
    (ha : ∀ w∈U3, Adm w) (f g : Nat)
    (hmem : ∀ i, i=f ∨ i=g → ∀ w∈U3, S (carry (q i) w))
    (a b : Wt) (hA : a∈U3) (hB : b∈U3)
    (left : ∀ w∈U3, 0≤orient (carry (q f) a) (carry (q f) b) (carry (q f) w))
    (right : ∀ w∈U3, orient (carry (q f) a) (carry (q f) b) (carry (q g) w)<0) :
    CertAny q V Adm f g ds dr := by
  refine ⟨a,b,-1,bary_U3 a hA,bary_U3 b hB,ha a hA,ha b hB,Or.inr rfl,?_,?_⟩
  · intro w hw
    apply Or.inl
    rw [dval_orient]
    let u := carry (q f) a
    let v := carry (q f) b
    let z := carry (q g) w
    have he : orient v u z= -1*orient u v z := by unfold orient; grind
    have hlt := right w hw
    change orient u v z<0 at hlt
    change ds≤ -1*orient u v z
    rw [←he]
    exact hgap _ _ _ (hmem f (Or.inl rfl) b hB) (hmem f (Or.inl rfl) a hA)
      (hmem g (Or.inr rfl) w hw) (by grind)
  · intro w hw
    rw [dval_orient]
    have := left w hw
    grind

theorem strict_own_edge (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Wt → Prop) (ds dr : Rat) (S : Point Rat → Prop) (hgap : TripleReserve S ds)
    (ha : ∀ w∈U3, Adm w) (f g : Nat)
    (hmem : ∀ i, i=f ∨ i=g → ∀ w∈U3, S (carry (q i) w))
    (hf : Counterclockwise (q f))
    (hs : StrictOutside (q f).a (q f).b (q g) ∨
      StrictOutside (q f).b (q f).c (q g) ∨ StrictOutside (q f).c (q f).a (q g)) :
    CertAny q V Adm f g ds dr := by
  have hm0 : e0∈U3 := by simp [U3]
  have hm1 : e1∈U3 := by simp [U3]
  have hm2 : e2∈U3 := by simp [U3]
  have strict (u v : Point Rat) (h : StrictOutside u v (q g)) (w : Wt) (hw : w∈U3) :
      orient u v (carry (q g) w)<0 := by
    have hh := carry_mem (q g) w hw
    simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with h'|h'|h' <;> rw [h'] <;> first | exact h.1 | exact h.2.1 | exact h.2.2
  have own (u v : Point Rat)
      (h : 0≤orient u v (q f).a ∧ 0≤orient u v (q f).b ∧ 0≤orient u v (q f).c)
      (w : Wt) (hw : w∈U3) : 0≤orient u v (carry (q f) w) := by
    have hh := carry_mem (q f) w hw
    simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with h'|h'|h' <;> rw [h'] <;> first | exact h.1 | exact h.2.1 | exact h.2.2
  unfold Counterclockwise orient at hf
  rcases hs with h|h|h
  · apply cert_edge q V Adm ds dr S hgap ha f g hmem e0 e1 hm0 hm1
    · simp only [carry_e0,carry_e1]
      exact own _ _ (by unfold orient; grind)
    · simpa only [carry_e0,carry_e1] using strict _ _ h
  · apply cert_edge q V Adm ds dr S hgap ha f g hmem e1 e2 hm1 hm2
    · simp only [carry_e1,carry_e2]
      exact own _ _ (by unfold orient; grind)
    · simpa only [carry_e1,carry_e2] using strict _ _ h
  · apply cert_edge q V Adm ds dr S hgap ha f g hmem e2 e0 hm2 hm0
    · simp only [carry_e2,carry_e0]
      exact own _ _ (by unfold orient; grind)
    · simpa only [carry_e2,carry_e0] using strict _ _ h

theorem closed_disjoint_cert (q : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (Adm : Wt → Prop) (ds dr : Rat) (S : Point Rat → Prop) (hgap : TripleReserve S ds)
    (ha : ∀ w∈U3, Adm w) (f g : Nat)
    (hmem : ∀ i, i=f ∨ i=g → ∀ w∈U3, S (carry (q i) w))
    (hf : Counterclockwise (q f)) (hg : Counterclockwise (q g))
    (hd : ∀ p, Closed (q f) p → Closed (q g) p → False) :
    CertAny q V Adm f g ds dr ∨ CertAny q V Adm g f ds dr := by
  have hs := strict_separator_of_closed_disjoint _ _ hf hg hd
  unfold StrictSeparator at hs
  rcases hs with h|h|h|h|h|h
  · exact Or.inl (strict_own_edge _ _ _ _ _ _ hgap ha _ _ hmem hf (Or.inl h))
  · exact Or.inl (strict_own_edge _ _ _ _ _ _ hgap ha _ _ hmem hf (Or.inr (Or.inl h)))
  · exact Or.inl (strict_own_edge _ _ _ _ _ _ hgap ha _ _ hmem hf (Or.inr (Or.inr h)))
  · exact Or.inr (strict_own_edge _ _ _ _ _ _ hgap ha _ _ (fun i he => hmem i he.symm) hg (Or.inl h))
  · exact Or.inr (strict_own_edge _ _ _ _ _ _ hgap ha _ _ (fun i he => hmem i he.symm) hg (Or.inr (Or.inl h)))
  · exact Or.inr (strict_own_edge _ _ _ _ _ _ hgap ha _ _ (fun i he => hmem i he.symm) hg (Or.inr (Or.inr h)))

#print axioms closed_disjoint_cert
end ConvexUnfolding.SectionK.ExteriorSAT
