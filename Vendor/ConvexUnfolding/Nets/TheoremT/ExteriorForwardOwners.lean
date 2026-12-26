module

public import ConvexUnfolding.Nets.Fibers.DoubletClassification

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact owners of the forward doublet routing

Reading the nine bits of one good block suffices to identify its three
owners. The candidate labels are constant on every cut edge, and the
three-root forest supplies a path to a root.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.DoubletClassification ConvexUnfolding.CountingSimplePadding

theorem forward_block_bit (ss bs : List Bool) (hl : bs.length=ss.length)
    (t j : Nat) (ht : t<ss.length) (hj : j<9) :
    bit (srcWord ss bs) (9*t+j)=(goodBlock (ss.getD t false) (bs.getD t false)).getD j false := by
  induction ss generalizing t bs with
  | nil => simp at ht
  | cons s ss ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      cases t with
      | zero => simpa only [Nat.mul_zero,Nat.zero_add,List.getD_cons_zero,srcWord] using
          bit_goodBlock s b (srcWord ss bs) j hj
      | succ t =>
        rw [srcWord,show 9*(t+1)+j=9+(9*t+j) by omega,← bit_drop,goodBlock_drop]
        exact ih bs (by simpa using hl) t (by simpa using ht)

/-- Every one of the four literal good blocks preserves the intended owner
on its cut labels. The first rung, which would refer to the preceding block,
is retained in all four cases. -/
theorem good_block_same_owner (ss bs : List Bool) (hl : bs.length=ss.length)
    (t j k : Nat) (ht : t<ss.length) (hj : j<3) (hk : k<3)
    (hb : bit (srcWord ss bs) (3*(3*t+j)+k)=false) :
    let O := CountingPadding.owners (liftBits ss)
    ownerLabel O (primEnds (3*t+j) k).1=ownerLabel O (primEnds (3*t+j) k).2 := by
  let O := CountingPadding.owners (liftBits ss)
  have hl0 : ownerLabel O (3+(3*t+0))=0 :=
    lifted_label ss t 0 ht (by decide)
  have hl1 : ownerLabel O (3+(3*t+1))=CountingPadding.owner (ss.getD t false) :=
    lifted_label ss t 1 ht (by decide)
  have hl2 : ownerLabel O (3+(3*t+2))=1 :=
    lifted_label ss t 2 ht (by decide)
  have hp0 : 2+(3*t+1)=3+(3*t+0) := by omega
  have hp1 : 2+(3*t+2)=3+(3*t+1) := by omega
  rw [show 3*(3*t+j)+k=9*t+(3*j+k) by omega,forward_block_bit ss bs hl t (3*j+k) ht (by omega)] at hb
  change ownerLabel O (primEnds (3*t+j) k).1=ownerLabel O (primEnds (3*t+j) k).2
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
    cases hs : ss.getD t false <;> cases hβ : bs.getD t false
  all_goals
    simp only [hs,hβ] at hb
    simp [goodBlock,pinned] at hb
  all_goals
    simp only [primEnds,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,
      show ¬(1:Nat)=0 by decide,ite_true,ite_false,hp0,hp1,hl0,hl1,hl2,hs] <;> rfl

theorem forward_owner_word (ss bs : List Bool) (hl : bs.length=ss.length) :
    IsOwnerWord (3*ss.length) (srcWord ss bs) (CountingPadding.owners (liftBits ss)) := by
  let O := CountingPadding.owners (liftBits ss)
  let N := 3*ss.length
  let S := srcWord ss bs
  have h3 : ThreeRootCut N S := (source_patch_duality N S (by
    rw [show S=srcWord ss bs from rfl,srcWord_length ss bs hl]
    unfold N; omega)).mp (srcWord_patchTree ss bs hl)
  have hsame : ∀ p q, PAdj N S p q → ownerLabel O p=ownerLabel O q := by
    rintro p q ⟨i,k,hi,hk,hb,hpq⟩
    obtain ⟨t,j,ht,hj,rfl⟩ : ∃ t j, t<ss.length ∧ j<3 ∧ i=3*t+j :=
      ⟨i/3,i%3,by unfold N at hi; omega,by omega,by omega⟩
    have h := good_block_same_owner ss bs hl t j k ht hj hk hb
    rcases hpq with ⟨ep,eq⟩|⟨eq,ep⟩
    · rw [← ep,← eq]; exact h
    · rw [← ep,← eq]; exact h.symm
  refine ⟨by simp [CountingPadding.owners,liftBits_length],?_⟩
  intro i hi
  obtain ⟨c,hc,hr⟩ := h3.2.2.1 i hi
  have hh := reach_label (ownerLabel O) hsame hr
  have hh' : c=O.getD i 0 := by
    simpa [ownerLabel,hc,show ¬3+i<3 by omega] using hh
  exact ⟨hh' ▸ hc,hh' ▸ hr⟩

#print axioms forward_owner_word
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
