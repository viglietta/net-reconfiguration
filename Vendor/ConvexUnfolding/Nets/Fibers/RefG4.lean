module

public import ConvexUnfolding.Nets.Fibers.MaskDecodeFacts
public import ConvexUnfolding.Nets.Body.Closed

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# G4 for the actual reference points `Con.refPoint`

Proved, for every height function `H`, every valid word `x` and the final reference
`o = Con.reference H x`:
* `refP_pt`: at every label `v < 285`, `Ext.refP o v = G4.pt v` (the footprint `(x, y)` of the
  reference point is the `Cert.vtab` footprint used by `G4`);
* `g4_spec_ref`: `G4.g4_spec` with `G4.pt` replaced by `Ext.refP o` (the score inequalities of
  Lemma 4.4 for candidate parents, own-guard helpers and `|e_y| < 1`, at the actual reference).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.RG4

open ConvexUnfolding.SectionH.FixedSupport ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionI.Fib.G4 ConvexUnfolding.SectionI.Fib.L43
open ConvexUnfolding.SectionI.Interface (W srcN)

theorem footTable_pt (v : Nat) (hv : v < 901) : Con.RefSem.footTable v = pt v := by
  unfold Con.RefSem.footTable pt
  have hl : v < vtab.length := by rw [Con.RefSem.vtab_length]; exact hv
  rw [List.getElem?_eq_getElem hl]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  simp only [Rat.div_def, Rat.one_mul]

/-- **Footprint of the actual reference = the `vtab` footprint of `G4`**, labels below `285`. -/
theorem refP_pt (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output) (h : Con.reference H x = some o)
    (v : Nat) (hv : v < 285) : Ext.refP o v = pt v := by
  rw [Con.RefSem.footprint_reference H x src hx o h v (Or.inl hv)]
  unfold Con.RefSem.unshift
  simp only [hv, ite_true]
  exact footTable_pt v (by omega)

theorem helper_lt (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (y : Nat) (hy : isHelper (guardOf c) y = true) :
    y < 285 := by
  obtain ⟨s0, s1, s2⟩ := MD.starts
  unfold isHelper at hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
  rcases hc with rfl | rfl | rfl
  · rw [s0] at hy; omega
  · rw [s1] at hy; omega
  · rw [s2] at hy; omega

theorem start_lt (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (k : Nat) (hk : k < 68) :
    (guardOf c).vertexStart + k < 285 := by
  obtain ⟨s0, s1, s2⟩ := MD.starts
  rcases hc with rfl | rfl | rfl
  · rw [s0]; omega
  · rw [s1]; omega
  · rw [s2]; omega

/-- **G4 at the actual reference points.** -/
theorem g4_spec_ref (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output) (h : Con.reference H x = some o)
    (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (y : Nat) (hy : y ∈ candidates c) :
    mu c < dot (sub (Ext.refP o y) (Ext.refP o c)) (sub O (Ext.refP o c)) ∧
    (∀ k, k < 68 → (1:Rat)/64 < dot (sub (Ext.refP o y) (Ext.refP o c))
      (sub (Ext.refP o ((guardOf c).vertexStart + k)) (Ext.refP o c))) ∧
    -1 < (sub (Ext.refP o y) (Ext.refP o c)).2 ∧ (sub (Ext.refP o y) (Ext.refP o c)).2 < 1 := by
  have hyh : isHelper (guardOf c) y = true := by
    unfold candidates at hy; exact (List.mem_filter.mp hy).2
  have hyl := helper_lt c hc y hyh
  have hcl : c < 285 := by omega
  rw [refP_pt H x src hx o h y hyl, refP_pt H x src hx o h c hcl]
  obtain ⟨h1, h2, h3⟩ := g4_spec c hc y hy
  refine ⟨h1, ?_, h3⟩
  intro k hk
  rw [refP_pt H x src hx o h _ (start_lt c hc k hk)]
  exact h2 k hk

end ConvexUnfolding.SectionI.Fib.RG4
