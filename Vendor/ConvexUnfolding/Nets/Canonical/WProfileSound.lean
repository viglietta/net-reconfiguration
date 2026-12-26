module

public import ConvexUnfolding.Nets.Canonical.WCoreProfile

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite comparison certificates preserve the glued supporting corners
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep

noncomputable section

def wAxisValue (Q : Nat → Nat → Point Rat) (a b tag i j : Nat) : Rat :=
  let f := if tag/6=0 then a else b
  let k := tag/2%3
  let sg : Rat := if tag%2=0 then 1 else -1
  sg*pdet (sub (Q f ((k+1)%3)) (Q f k)) (sub (Q b j) (Q a i))

/-- Each surviving equality is a structural identity. Its designated endpoint has a mate on the other face. -/
theorem w_cell_sound (fc : Nat → Tri3) (Q : Nat → Nat → Point Rat)
    (rep : Nat → Nat → Nat) (lookup : Nat → Nat) (m a b code i j : Nat) (hi : i<3) (hj : j<3)
    (hg : ∀ f h, (f=a ∨ f=b) → (h=a ∨ h=b) → ∀ k l, k<3 → l<3 →
      rep f k=rep h l → Q f k=Q h l)
    (hsep : 0<isd (wNearAxis fc a b (code%16+2)) (pt (cid fc a i)) (pt (cid fc b j)) →
      0<wAxisValue Q a b (code%16) i j)
    (hrow : ∀ r, r<m → lookup r=wPackedRow a b i j (code%16) →
      isd (wNearAxis fc a b (code%16+2)) (pt (cid fc a i)) (pt (cid fc b j))=0 →
      0<wAxisValue Q a b (code%16) i j)
    (hc : wProfileCell fc rep lookup m a b code i j=true) :
    0<wAxisValue Q a b (code%16) i j ∨ (wAxisValue Q a b (code%16) i j=0 ∧
      (if code/16%2=0 then wMate rep a i b else wMate rep b j a)=true) := by
  unfold wProfileCell at hc
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  rcases hc with h|⟨hz,h|⟨hid,hm⟩⟩
  · exact Or.inl (hsep h)
  · exact Or.inl (hrow _ (by omega) h.2.2 hz)
  · refine Or.inr ⟨?_,hm⟩
    dsimp only [wAxisValue]
    rw [w_identity_zero Q rep a b i j (code%16) hi hj hg hid]
    exact Rat.mul_zero _

theorem w_mate_glued (rep : Nat → Nat → Nat) (Q : Nat → Nat → Point Rat)
    (a i b : Nat) (hm : wMate rep a i b=true)
    (hg : ∀ j, j<3 → rep a i=rep b j → Q a i=Q b j) :
    ∃ j, j<3 ∧ rep a i=rep b j ∧ Q a i=Q b j := by
  obtain ⟨j,hj,hr⟩ := List.any_eq_true.mp hm
  have h := List.mem_range.mp hj
  have e := beq_iff_eq.mp hr
  exact ⟨j,h,e,hg j h e⟩

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_cell_sound
