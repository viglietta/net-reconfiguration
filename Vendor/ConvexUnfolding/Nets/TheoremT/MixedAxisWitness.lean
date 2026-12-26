module
public import ConvexUnfolding.Nets.TheoremT.MixedAxisAlgebra
public import ConvexUnfolding.Nets.Unfoldings.StrictTriangleAxis

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# From one integer table entry to an actual strict separating side
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionK.SourcePairs

theorem cyclic_inside (A : Triangle Rat) (hcc : Counterclockwise A) (i : Fin 3) :
    ∀ k : Fin 3, 0≤orient (corner A i) (corner A ⟨(i.val+1)%3,Nat.mod_lt _ (by decide)⟩) (corner A k) := by
  intro k
  rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases k with rfl|rfl|rfl <;>
    simp [Counterclockwise,corner,orient] at * <;> grind

theorem line_to_axis (A B : Triangle Rat) (a b : Nat → Column) (i : Nat) (hi : i<3)
    (u v : Rat) (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) (hcc : Counterclockwise A)
    (ha : ∀ k : Fin 3, corner A k=point (a k.val) u v)
    (hb : ∀ k : Fin 3, corner B k=point (b k.val) u v)
    (hrow : [0,1,2].all (fun h => positive (signLine false
      (testLine (a i) (a ((i+1)%3)) (a i) (b h))))=true) : StrictAxis A B := by
  let p : Fin 3 := ⟨i,hi⟩
  let q : Fin 3 := ⟨(i+1)%3,Nat.mod_lt _ (by decide)⟩
  refine ⟨p,q,cyclic_inside A hcc p,?_⟩
  intro k
  have hm : k.val∈[0,1,2] := by rcases fin3_cases k with rfl|rfl|rfl <;> decide
  have h := comparison_positive false _ _ _ _ (List.all_eq_true.mp hrow k.val hm) u v hu hv
  rw [ha p,ha q,hb k]
  change 0 < (-1:Rat)*orient (point (a i) u v) (point (a ((i+1)%3)) u v) (point (b k.val) u v) at h
  change orient (point (a i) u v) (point (a ((i+1)%3)) u v) (point (b k.val) u v)<0
  grind

def edgeCheck (code : Nat) (a b : Nat → Column) := [0,1,2].all (fun h =>
  positive (signLine false (testLine (a (code%3)) (a ((code%3+1)%3)) (a (code%3)) (b h))))

private theorem choose_line (code : Nat) (r : Bool) (a b : Nat → Column)
    (S E : Triangle Rat) (u v : Rat) (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1)
    (hS : Counterclockwise S) (hE : Counterclockwise E)
    (hs : ∀ n : Fin 3, corner S n=point (a n.val) u v)
    (he : ∀ n : Fin 3, corner E n=point (b n.val) u v)
    (h : (if code=15 then r else decide (code<6) &&
      edgeCheck code (if code<3 then b else a) (if code<3 then a else b))=true) :
    r=true ∨ StrictAxis S E ∨ StrictAxis E S := by
  split at h
  · exact Or.inl h
  · have hl := (Bool.and_eq_true_iff.mp h).2
    by_cases hc : code<3
    · simp only [ite_eq_left hc] at hl
      exact Or.inr (Or.inr (line_to_axis E S b a (code%3) (Nat.mod_lt _ (by decide)) u v hu hv hE he hs hl))
    · simp only [ite_eq_right hc] at hl
      exact Or.inr (Or.inl (line_to_axis S E a b (code%3) (Nat.mod_lt _ (by decide)) u v hu hv hS hs he hl))

theorem mixed_axis (row k : Nat) (S E : Triangle Rat) (u v : Rat)
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) (hS : Counterclockwise S) (hE : Counterclockwise E)
    (hs : ∀ n : Fin 3, corner S n=point (site (at3 (shape k) n.val)) u v)
    (he : ∀ n : Fin 3, corner E n=point (extPt (exteriorRow row).1 (at3 (tabLabels (exteriorRow row).2) n.val)) u v)
    (h : oneCheck row k=true) :
    commonRoot (shape k) (tabLabels (exteriorRow row).2)=true ∨ StrictAxis S E ∨ StrictAxis E S := by
  exact choose_line (axisCode row k) _ (fun i => site (at3 (shape k) i))
    (fun i => extPt (exteriorRow row).1 (at3 (tabLabels (exteriorRow row).2) i))
    S E u v hu hv hS hE hs he h

theorem encode_row_bound (j f : Nat) (hj : j<7) (hf : f<1797) (h : j=6 ↔ f<561) :
    encodeRow j f<7977 ∧ exteriorRow (encodeRow j f)=(j,f) := by
  by_cases h6 : j=6
  · obtain rfl := h6
    have hlt := h.mp rfl
    rw [encodeRow,ite_eq_left rfl]
    exact ⟨by omega,by rw [exteriorRow,ite_eq_left hlt]⟩
  · have hl : 561≤f := by omega
    have hs : f-561<1236 := by omega
    rw [encodeRow,ite_eq_right h6]
    constructor
    · omega
    · rw [exteriorRow,ite_eq_right (show ¬561+j*1236+(f-561)<561 by omega),
        show 561+j*1236+(f-561)-561=1236*j+(f-561) by omega]
      simp only [Nat.mul_add_div (by decide : 0<1236),Nat.div_eq_of_lt hs,Nat.add_zero,
        Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hs,Prod.mk.injEq]
      exact ⟨trivial,by omega⟩

#print axioms mixed_axis
end ConvexUnfolding.SectionK.MixedFaces
