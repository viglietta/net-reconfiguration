module

public import ConvexUnfolding.Nets.Fibers.RootMask

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The score at a root, split over the descendant set (AMB Lemma 4.4, helper part)

Proved:
* `lsum_filter_le`, `lsum_split` (generic): dropping nonpositive terms, with one exceptional term
  bounded by `B ≥ 0`;
* `score_split`: let `S` be a duplicate-free list of descendants of `X_c` of the shape given by
  Lemma 4.3 (`HU.desc_mask_dec`: `X_c`, sources, `C_c`, own-guard helpers), let the layout positions
  of the fixed labels be the actual reference footprint (`pos v = Ext.refP o v` for `v < 285`,
  `o = Con.reference H x`), let the parent `y` be a G4 candidate, and let every helper in `S` have
  nonnegative curvature. Then
  `q(X_c) ≤ Σ_{z ∈ S, z source} κ_z e·(p_c − p_z) + B`
  for any bound `B ≥ 0` of the `C_c` term. The helper terms are `≤ 0` by `RG4.g4_spec_ref`
  (`e·(p_z − X_c) > 1/64`) and the `X_c` term vanishes.

-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.SS

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.SectionI.Fib.L43 ConvexUnfolding.SectionI.Fib.MC
open ConvexUnfolding.SectionI.Interface (W srcN)

theorem lsum_filter_le (l : List Nat) (f : Nat → Rat) (P : Nat → Bool)
    (h : ∀ z ∈ l, P z = false → f z ≤ 0) : lsum l f ≤ lsum (l.filter P) f := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have ih' := ih (fun z hz => h z (List.mem_cons_of_mem a hz))
    rw [lsum_cons]
    cases hP : P a
    · rw [List.filter_cons_of_neg (by simp [hP])]
      have := h a List.mem_cons_self hP
      grind
    · rw [List.filter_cons_of_pos hP, lsum_cons]
      grind

theorem lsum_split (S : List Nat) (hS : S.Nodup) (f : Nat → Rat) (P : Nat → Bool) (b : Nat) (B : Rat)
    (hB0 : 0 ≤ B) (hb : b ∈ S → P b = false → f b ≤ B)
    (hrest : ∀ z ∈ S, P z = false → z ≠ b → f z ≤ 0) : lsum S f ≤ lsum (S.filter P) f + B := by
  induction S with
  | nil => show (0:Rat) ≤ 0 + B; grind
  | cons a l ih =>
    rw [List.nodup_cons] at hS
    have ih' := ih hS.2 (fun h hp => hb (List.mem_cons_of_mem a h) hp)
      (fun z hz hp hzb => hrest z (List.mem_cons_of_mem a hz) hp hzb)
    rw [lsum_cons]
    cases hP : P a
    · rw [List.filter_cons_of_neg (by simp [hP])]
      by_cases hab : a = b
      · subst hab
        have h1 := hb List.mem_cons_self hP
        have h2 := lsum_filter_le l f P (fun z hz hp => hrest z (List.mem_cons_of_mem _ hz) hp
          (fun h => hS.1 (h ▸ hz)))
        grind
      · have := hrest a List.mem_cons_self hP hab
        grind
    · rw [List.filter_cons_of_pos hP, lsum_cons]
      grind

/-- Source labels `285 ≤ z < 285 + N`. -/
def srcB (N z : Nat) : Bool := decide (285 ≤ z) && decide (z < 285 + N)

/-- **The score at `X_c`: helpers drop out.** -/
theorem score_split (H : W → Nat) (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x = some src)
    (o : ConvexUnfolding.SectionD.BinarySourceAssembly.Output) (href : Con.reference H x = some o)
    (N c y : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (S : List Nat) (hSn : S.Nodup)
    (hshape : ∀ z ∈ S, z = c ∨ Src N z ∨ z = baseOf c ∨ G4.isHelper (G4.guardOf c) z = true)
    (hcand : y ∈ G4.candidates c)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat) (lf : Nat → Nat → Nat) (nb : Nat → List Nat)
    (hpos : ∀ v, v < 285 → pos v = Ext.refP o v)
    (hhelp : ∀ z ∈ S, G4.isHelper (G4.guardOf c) z = true → 0 ≤ kap pos u lf z (nb z))
    (B : Rat) (hB0 : 0 ≤ B)
    (hbase : baseOf c ∈ S → kap pos u lf (baseOf c) (nb (baseOf c)) *
      dot (sub (pos y) (pos c)) (sub (pos c) (pos (baseOf c))) ≤ B) :
    qS pos u lf nb S (sub (pos y) (pos c)) (pos c) ≤
      lsum (S.filter (srcB N)) (fun z => kap pos u lf z (nb z) * dot (sub (pos y) (pos c)) (sub (pos c) (pos z))) + B := by
  unfold qS
  have hbs : srcB N (baseOf c) = false := by
    obtain ⟨_, hbv⟩ := HU.rows_of c hc
    unfold srcB baseOf
    rcases hbv with h | h | h <;> rw [h] <;> simp
  apply lsum_split S hSn _ (srcB N) (baseOf c) B hB0 (fun h _ => hbase h)
  intro z hz hP hzb
  rcases hshape z hz with h | h | h | h
  · subst h
    simp only [sub, dot]
    grind
  · exfalso; unfold Src at h; unfold srcB at hP; simp at hP; omega
  · exact absurd h hzb
  · -- a helper: `κ_z ≥ 0` and `e·(p_c − p_z) < 0` (G4)
    have hk := hhelp z hz h
    have hyl : y < 285 := RG4.helper_lt c hc y (List.mem_filter.mp (by unfold G4.candidates at hcand; exact hcand)).2
    have hcl : c < 285 := by omega
    have hz' : G4.isHelper (G4.guardOf c) z = true := h
    unfold G4.isHelper at hz'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz'
    obtain ⟨k, hk68, rfl⟩ : ∃ k, k < 68 ∧ z = (G4.guardOf c).vertexStart + k :=
      ⟨z - (G4.guardOf c).vertexStart, by omega, by omega⟩
    have hg := (RG4.g4_spec_ref H x src hx o href c hc y hcand).2.1 k hk68
    rw [← hpos y hyl, ← hpos c hcl, ← hpos _ (RG4.start_lt c hc k hk68)] at hg
    simp only [G4.dot, G4.sub] at hg
    simp only [dot, sub]
    have key : ∀ (a d : Rat), 0 ≤ a → d ≤ 0 → a * d ≤ 0 := by
      intro a d ha hd
      have := Rat.mul_nonneg ha (show 0 ≤ -d by grind)
      grind
    apply key _ _ hk
    grind

end ConvexUnfolding.SectionI.Fib.SS
