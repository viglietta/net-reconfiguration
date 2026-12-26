module

public import ConvexUnfolding.Nets.Canonical.WFrameField
public import ConvexUnfolding.Nets.Canonical.WDepthBudget

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Signed W recurrence from raw edge strains at the three indexed corners
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

noncomputable section

def wPickIndex (s : Step) (k : Fin 3) : Nat :=
  if k.val=0 then sKa s else if k.val=1 then sKb s else sKc s

theorem w_step_indices (s : Step) (a : sKa s<3) (b : sKb s<3) (hab : sKa s≠sKb s)
    (k : Fin 3) : wPickIndex s k<3 := by
  rcases fin3_cases k with rfl|rfl|rfl
  · exact a
  · exact b
  · change 3 - sKa s - sKb s < 3
    omega

theorem w_step_nondegenerate (fc : Nat → Tri3) (depth : Nat → Nat) (s : Step)
    (h : wBoundStep fc depth s=true) : psq (uS fc s)≠0 ∧ pdet (uS fc s) (vS fc s)≠0 := by
  have h' := of_decide_eq_true h
  obtain ⟨_,_,_,_,hu,hd,_⟩ := h'
  constructor
  · intro he
    rw [he] at hu
    exact (by decide : ¬(1:Rat)≤0) hu
  · intro he
    rw [he,Rat.abs_zero] at hd
    exact (by decide : ¬(1:Rat)≤0) hd

/-- The recurrence retains the actual W child corner order, including root steps. -/
theorem w_step_from_strain (fc : Nat → Tri3) (H : Nat → Rat) (s : Step) (U : Nat → Point Rat)
    (ha : sKa s<3) (hb : sKb s<3) (hab : sKa s≠sKb s) (hd : pdet (uS fc s) (vS fc s)≠0)
    (hs : ∀ k l, k<3 → l<3 → 2*dot (sub (cpt fc (sG s) l) (cpt fc (sG s) k)) (sub (U l) (U k))=
      (H (cid fc (sG s) l)-H (cid fc (sG s) k))*(H (cid fc (sG s) l)-H (cid fc (sG s) k))) :
    fstep (zS0 fc s) (zOf fc H s) (uS fc s) (U (sKa s)) (U (sKb s))=U (sKc s) := by
  let t : Triangle Rat := ⟨cpt fc (sG s) (sKa s),cpt fc (sG s) (sKb s),cpt fc (sG s) (sKc s)⟩
  let h := fun k => H (cid fc (sG s) (wPickIndex s k))
  let u := fun k => U (wPickIndex s k)
  have corner' (k : Fin 3) : corner t k=cpt fc (sG s) (wPickIndex s k) := by
    rcases fin3_cases k with rfl|rfl|rfl <;> rfl
  have hstr (k l : Fin 3) : 2*dot (sub (corner t l) (corner t k)) (sub (u l) (u k))=
      (h l-h k)*(h l-h k) := by
    rw [corner',corner']
    exact hs _ _ (w_step_indices s ha hb hab k) (w_step_indices s ha hb hab l)
  exact viewFieldStep_of_strain t h u hd hstr

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_step_nondegenerate
#print axioms ConvexUnfolding.SectionJ.Canonical.w_step_from_strain
