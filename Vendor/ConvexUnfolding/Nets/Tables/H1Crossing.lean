module

public import ConvexUnfolding.Nets.Fibers.FwdTri

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

A proper crossing of one oriented edge of each developed triangle furnishes a
common interior point. The crossing point rules out their other four candidate
separators. The original strict inequalities exclude the first two.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics

private theorem h1_lt_excludes_le {a b : Rat} (h : a<b) (h' : b≤a) : False := by grind only

theorem h1_crossing_interiors (s t : Triangle Rat) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (hab : 0<orient s.a s.b t.a) (hae : orient s.a s.b t.b<0)
    (hbc : orient t.a t.b s.a<0) (hba : 0<orient t.a t.b s.b) :
    ∃ p, Interior s p ∧ Interior t p := by
  let a := orient s.a s.b t.a
  let b := -orient s.a s.b t.b
  let c := -orient t.a t.b s.a
  let d := orient t.a t.b s.b
  let n := a+b
  have hn : 0<n := by change 0<orient s.a s.b t.a + -orient s.a s.b t.b; grind only
  have hc : 0<c := by change 0 < -orient t.a t.b s.a; grind only
  have hb : 0<b := by change 0 < -orient s.a s.b t.b; grind only
  have hdc : d+c=n := by unfold n a b c d orient; grind
  have he : d/n+c/n+0=1 := by
    have heq := Rat.mul_inv_cancel n (Rat.ne_of_gt hn)
    simp only [Rat.div_def]; grind
  have he' : b/n+a/n+0=1 := by
    have heq := Rat.mul_inv_cancel n (Rat.ne_of_gt hn)
    have hh : b+a=n := by dsimp only [n]; grind
    simp only [Rat.div_def]; grind
  have hcross : combination s (d/n) (c/n) 0 = combination t (b/n) (a/n) 0 := by
    apply Prod.ext
    all_goals
      simp only [combination,Rat.div_def,Rat.zero_mul,Rat.add_zero]
      unfold a b c d orient
      grind
  let p := combination s (d/n) (c/n) 0
  have hsm : Closed s p := ⟨_,_,_,Rat.le_of_lt (positive_division hba hn),
    Rat.le_of_lt (positive_division hc hn),Rat.le_refl,he,rfl⟩
  have htm : Closed t p := ⟨_,_,_,Rat.le_of_lt (positive_division hb hn),
    Rat.le_of_lt (positive_division hab hn),Rat.le_refl,he',hcross⟩
  have hs1 := orient_bc_combination s _ _ _ he
  have hs2 := orient_ca_combination s _ _ _ he
  have ht1 := orient_bc_combination t _ _ _ he'
  have ht2 := orient_ca_combination t _ _ _ he'
  have ps1 : 0<orient s.b s.c p := hs1.symm ▸ Rat.mul_pos (positive_division hba hn) hs
  have ps2 : 0<orient s.c s.a p := hs2.symm ▸ Rat.mul_pos (positive_division hc hn) hs
  have pt1 : 0<orient t.b t.c p := by
    dsimp only [p]; rw [hcross,ht1]; exact Rat.mul_pos (positive_division hb hn) ht
  have pt2 : 0<orient t.c t.a p := by
    dsimp only [p]; rw [hcross,ht2]; exact Rat.mul_pos (positive_division hab hn) ht
  apply SectionI.Fib.FwdT.common_interior_of_not_edgeSeparated s t hs ht
  rintro (h|h|h|h|h|h)
  · exact h1_lt_excludes_le hab h.1
  · exact h1_lt_excludes_le ps1 (closed_in_exterior _ _ _ _ h htm)
  · exact h1_lt_excludes_le ps2 (closed_in_exterior _ _ _ _ h htm)
  · exact h1_lt_excludes_le hba h.2.1
  · exact h1_lt_excludes_le pt1 (closed_in_exterior _ _ _ _ h hsm)
  · exact h1_lt_excludes_le pt2 (closed_in_exterior _ _ _ _ h hsm)

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.h1_crossing_interiors
