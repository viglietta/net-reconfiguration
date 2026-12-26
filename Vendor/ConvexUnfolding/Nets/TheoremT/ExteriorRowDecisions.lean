module

public import ConvexUnfolding.Nets.Heights.FirstOrder
public import ConvexUnfolding.Nets.Heights.Nondegenerate

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact sign cases of the exterior first-order acceptance check
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorX1

open Lean.Grind ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext

theorem accepted_point_iff (R : List Row) (a : Row → Rat) :
    acceptFirstOrder (.point R) a=true ↔
      (∀ r∈R, a r≠0) ∧ ∃ r∈R, 0<a r := by
  simp only [acceptFirstOrder,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]

theorem accepted_edge_iff (R : List Row) (a : Row → Rat) :
    acceptFirstOrder (.edge R) a=true ↔ ∀ r∈R, 0<a r := by
  simp only [acceptFirstOrder,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨fun r hr => Rat.ne_of_gt (h r hr),h⟩⟩

theorem rejected_point_iff (R : List Row) (a : Row → Rat) :
    acceptFirstOrder (.point R) a=false ↔ (∃ r∈R, a r=0) ∨ ∀ r∈R, a r<0 := by
  constructor
  · intro h
    by_cases hz : ∃ r∈R, a r=0
    · exact Or.inl hz
    · apply Or.inr
      intro r hr
      have hn (i : Row) (hi : i∈R) : a i≠0 := fun hh => hz ⟨i,hi,hh⟩
      have hp : ¬0<a r := fun hh => by
        have ha := (accepted_point_iff R a).mpr ⟨hn,r,hr,hh⟩
        rw [h] at ha; contradiction
      have := hn r hr; grind
  · intro h
    cases he : acceptFirstOrder (.point R) a with
    | false => rfl
    | true =>
      obtain ⟨hn,⟨r,hr,hp⟩⟩ := (accepted_point_iff R a).mp he
      rcases h with ⟨i,hi,hz⟩|hh
      · exact False.elim (hn i hi hz)
      · have := hh r hr; grind

theorem rejected_edge_iff (R : List Row) (a : Row → Rat) :
    acceptFirstOrder (.edge R) a=false ↔ ∃ r∈R, a r≤0 := by
  constructor
  · intro hh
    apply Classical.byContradiction
    intro hn
    have hp (r : Row) (hr : r∈R) : 0<a r := by
      have h : ¬a r≤0 := fun h => hn ⟨r,hr,h⟩
      grind
    have he := (accepted_edge_iff R a).mpr hp
    rw [hh] at he; contradiction
  · rintro ⟨r,hr,hn⟩
    cases he : acceptFirstOrder (.edge R) a with
    | false => rfl
    | true => have := (accepted_edge_iff R a).mp he r hr; grind

theorem cross_pair_contact (P : Nat → Q2) (N : Nat) (e : W) (f g : Nat)
    (hf : f<1797) (hg : g<1797) (ha : inBOf N e f=false) (hb : inBOf N e g=true) :
    (f,g,classifyPair (layoutTri P N e f) (layoutTri P N e g))∈stateContacts P N e :=
  List.mem_flatMap.mpr ⟨f,List.mem_filter.mpr ⟨List.mem_range.mpr hf,by simp [ha]⟩,
    List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨List.mem_range.mpr hg,hb⟩,rfl⟩⟩

theorem cross_pair_row (P : Nat → Q2) (N : Nat) (e : W) (f g : Nat) (r : Row)
    (hf : f<1797) (hg : g<1797) (ha : inBOf N e f=false) (hb : inBOf N e g=true)
    (hr : r∈contactRows (classifyPair (layoutTri P N e f) (layoutTri P N e g))) :
    IsRow P N e f g r :=
  ⟨_,cross_pair_contact P N e f g hf hg ha hb,rfl,rfl,hr⟩

#print axioms rejected_point_iff
#print axioms rejected_edge_iff
end ConvexUnfolding.SectionK.ExteriorX1
