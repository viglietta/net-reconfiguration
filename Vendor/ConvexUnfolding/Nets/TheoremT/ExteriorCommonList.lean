module

public import ConvexUnfolding.Nets.TheoremT.ExteriorIntersectionVertices

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Size and extreme points of a supported common-corner list
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.FwdK

theorem dedup_nodup {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  have aux (t acc : List α) (h : acc.Nodup) : (List.eraseDupsBy.loop (· == ·) t acc).Nodup := by
    induction t generalizing acc with
    | nil => exact (List.reverse_perm acc).symm.nodup h
    | cons a t ih =>
      rw [List.eraseDupsBy.loop]
      cases he : acc.any (fun b => a==b) with
      | true => exact ih acc h
      | false =>
        apply ih
        refine List.nodup_cons.mpr ⟨?_,h⟩
        intro ha
        have ht : acc.any (fun b => a==b)=true := List.any_eq_true.mpr ⟨a,ha,by simp⟩
        rw [he] at ht
        contradiction
  exact aux l [] (by simp)

theorem chosen_fold_mem {α : Type} (op : α → α → α) (hop : ∀ a b, op a b=a ∨ op a b=b)
    (l : List α) (r : α) : l.foldl op r=r ∨ l.foldl op r∈l := by
  induction l generalizing r with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rcases ih (op r a) with he|hm
    · change l.foldl op (op r a)=r ∨ l.foldl op (op r a)∈a::l
      rw [he]
      rcases hop r a with hr|ha
      · exact Or.inl hr
      · exact Or.inr (by rw [ha]; simp)
    · exact Or.inr (List.mem_cons_of_mem _ hm)

theorem extrema_in_list (l : List Q2) (hn : l≠[]) : minQ2 l∈l ∧ maxQ2 l∈l := by
  have h (op : Q2 → Q2 → Q2) (hop : ∀ a b, op a b=a ∨ op a b=b) :
      l.foldl op (l.headD (0,0))∈l := by
    rcases chosen_fold_mem op hop l _ with he|hm
    · rw [he]
      cases l with
      | nil => contradiction
      | cons a l => simp
    · exact hm
  constructor
  · apply h (fun a b => if ltQ2 b a then b else a)
    intro a b; split <;> simp
  · apply h (fun a b => if ltQ2 a b then b else a)
    intro a b; split <;> simp

theorem supported_common_projection (s t : Triangle Rat) (u v : Rat) (h : Supports s t u v)
    (a b : Q2) (ha : a∈corners3 s ∧ a∈corners3 t) (hb : b∈corners3 s ∧ b∈corners3 t) :
    projection u v a=projection u v b := by
  have := h a ha.1 b hb.2
  have := h b hb.1 a ha.2
  grind

theorem missing_common_corner (s t : Triangle Rat) (hs : Counterclockwise s)
    (u v : Rat) (hn : u≠0 ∨ v≠0) (h : Supports s t u v) : ∃ a∈corners3 s, a∉corners3 t := by
  apply Classical.byContradiction
  intro hh
  have hsub (a : Q2) (ha : a∈corners3 s) : a∈corners3 t :=
    Classical.byContradiction (fun h => hh ⟨a,ha,h⟩)
  have hq (a : Q2) (ha : a∈corners3 s) := And.intro ha (hsub _ ha)
  have hab := supported_common_projection s t u v h _ _ (hq s.a (by simp [corners3])) (hq s.b (by simp [corners3]))
  have hac := supported_common_projection s t u v h _ _ (hq s.a (by simp [corners3])) (hq s.c (by simp [corners3]))
  have hz := projection_parallel u v hn s.a s.b s.a s.c hab hac
  exact (Rat.ne_of_gt hs) hz

theorem common_length_bound (s t : Triangle Rat) (C : List Q2) (h : C.Nodup)
    (hc : ∀ x∈C, x∈corners3 s ∧ x∈corners3 t) (he : ∃ a∈corners3 s, a∉corners3 t) : C.length≤2 := by
  obtain ⟨a,ha,ht⟩ := he
  have hsub : C ⊆ (corners3 s).erase a := by
    intro z hz
    have hc' := hc z hz
    have hn : z≠a := fun eq => ht (eq ▸ hc'.2)
    exact (List.mem_erase_of_ne hn).mpr hc'.1
  have hl := h.length_le_of_subset hsub
  rw [List.length_erase_of_mem ha] at hl
  exact hl

#print axioms common_length_bound
end ConvexUnfolding.SectionK.ExteriorSAT
