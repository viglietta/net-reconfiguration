module

public import ConvexUnfolding.Development.MaskPermutation
public import ConvexUnfolding.Nets.Fibers.CutPerm
public import ConvexUnfolding.Nets.Unfoldings.RowPullback

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Corollary T on a selected and reordered list of actual records
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib.CP

def wPickTriangle (r : Nat → Nat) (p : Nat → Order) (X : Nat → Triangle Rat) (f : Nat) :=
  permute (p f) (X (r f))

def wPickField (r : Nat → Nat) (p : Nat → Order) (U : Nat → Fin 3 → Point Rat) (f : Nat) (k : Fin 3) :=
  U (r f) ((p f).index k)

theorem w_cort_pick (N n : Nat) (r : Nat → Nat) (p : Nat → Order)
    (hr : ∀ i, i<n → r i<N) (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (C Γ : Rat) (ht : CorTF N X L U (AdmW 4) C Γ) :
    CorTF n (wPickTriangle r p X) (wPickTriangle r p L) (wPickField r p U) (AdmW 4) C Γ := by
  let sig := fun f => ((p f).first,(p f).second,(p f).third)
  have hp (i : Nat) : Perm3 (sig i) := by
    dsimp only [sig]
    cases p i <;> decide
  apply corTF_pt n (fun f => X (r f)) (fun f => L (r f)) (fun f => U (r f)) (AdmW 4) C Γ _ sig hp (admW_place 4)
  refine ⟨?_,?_⟩
  · intro f g a b c hf hg
    exact ht.1 (r f) (r g) a b c (hr f hf) (hr g hg)
  · intro f g a b c hf hg
    exact ht.2 (r f) (r g) a b c (hr f hf) (hr g hg)

theorem w_cort_reference (n : Nat) (X L P : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (C Γ : Rat) (ht : CorTF n X L U (AdmW 4) C Γ) (hp : ∀ f, f<n → L f=P f) :
    CorTF n X P U (AdmW 4) C Γ := by
  obtain ⟨h0,h1⟩ := ht
  refine ⟨?_,?_⟩
  · intro f g a b c hf hg ha hb hc h
    apply h0 f g a b c hf hg ha hb hc
    simpa only [Dval,hp f hf,hp g hg] using h
  · intro f g a b c hf hg ha hb hc he h
    apply h1 f g a b c hf hg ha hb hc
    · simpa only [Dval,hp f hf,hp g hg] using he
    · simpa only [D1val,hp f hf,hp g hg] using h

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_cort_pick
#print axioms ConvexUnfolding.SectionJ.Canonical.w_cort_reference
