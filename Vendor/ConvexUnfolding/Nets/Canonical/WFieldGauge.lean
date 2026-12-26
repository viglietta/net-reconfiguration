module

public import ConvexUnfolding.Nets.Canonical.FieldWitness

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Comparing a W field in an arbitrary root gauge to the normalized run

A complex-affine field matches the two prescribed root values. Subtracting it
commutes with the signed recurrence on every face. The unchanged recurrence
witness theorem then identifies the field at every processed corner.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows

noncomputable section

def wGaugeSub (fc : Nat → Tri3) (U : Nat → Nat → Point Rat) (α β : Point Rat) (g k : Nat) : Point Rat :=
  sub (U g k) (caff α β (cpt fc g k))

private theorem w_add_back (u v : Point Rat) : add (sub u v) v=u := by
  apply Prod.ext <;> simp only [add,sub] <;> grind

private theorem w_sub_self (u : Point Rat) : sub u u=((0:Rat),(0:Rat)) := by
  apply Prod.ext <;> simp only [sub] <;> grind

theorem w_gauge_step (fc : Nat → Tri3) (zf : Step → Point Rat) (U : Nat → Nat → Point Rat)
    (α β : Point Rat) (s : Step)
    (hka : sKa s<3) (hkb : sKb s<3) (hne : sKa s≠sKb s)
    (hu : psq (uS fc s)≠0)
    (ha : hingeA (wGaugeSub fc U α β) s=wGaugeSub fc U α β (sG s) (sKa s))
    (hb : hingeB (wGaugeSub fc U α β) s=wGaugeSub fc U α β (sG s) (sKb s))
    (hstep : fstep (zS0 fc s) (zf s) (uS fc s) (U (sG s) (sKa s)) (U (sG s) (sKb s))=
      U (sG s) (sKc s)) :
    stepWitness fc zf (wGaugeSub fc U α β) s=true := by
  let g := sG s
  let a := sKa s
  let b := sKb s
  let c := sKc s
  let V := wGaugeSub fc U α β
  have h := fstep_caff (zS0 fc s) (zf s) (V g a) (V g b) α β
    (cpt fc g a) (cpt fc g b) (cpt fc g c) (footRatio_mul (uS fc s) (vS fc s) hu)
  have hA : add (V g a) (caff α β (cpt fc g a))=U g a := w_add_back _ _
  have hB : add (V g b) (caff α β (cpt fc g b))=U g b := w_add_back _ _
  rw [hA,hB] at h
  change fstep (zS0 fc s) (zf s) (uS fc s) (U g a) (U g b)=
    add (fstep (zS0 fc s) (zf s) (uS fc s) (V g a) (V g b)) (caff α β (cpt fc g c)) at h
  rw [hstep] at h
  have hC : V g c=fstep (zS0 fc s) (zf s) (uS fc s) (V g a) (V g b) := by
    change sub (U g c) _=_
    rw [h]
    apply Prod.ext <;> simp only [add,sub] <;> grind
  apply List.all_eq_true.mpr
  intro k hk
  apply decide_eq_true
  rw [ha,hb]
  by_cases e : k=sKa s
  · simp only [newVals,e,ite_true]
  by_cases e' : k=sKb s
  · simp only [newVals,e',Ne.symm hne,ite_false,ite_true]
  · have he : k=sKc s := by
      have hh := List.mem_range.mp hk
      unfold sKc
      omega
    simp only [newVals,e,e',ite_false]
    rw [he]
    exact hC

/-- Propagate the root normalization, with the step relation on the literal face and corner labels. -/
theorem w_gauge_run (fc : Nat → Tri3) (zf : Step → Point Rat) (ss : List Step)
    (root : Nat) (U : Nat → Nat → Point Rat) (hr : readyRun [] ss=true)
    (hroot : psq (sub (cpt fc root 1) (cpt fc root 0))≠0)
    (hs : ∀ s∈ss, sKa s<3 ∧ sKb s<3 ∧ sKa s≠sKb s ∧ psq (uS fc s)≠0 ∧
      (sG s=sF s → sG s=root ∧ sKa s=0 ∧ sKb s=1) ∧
      (sG s≠sF s → cid fc (sG s) (sKa s)=cid fc (sF s) (sFa s) ∧
        cid fc (sG s) (sKb s)=cid fc (sF s) (sFb s) ∧
        U (sG s) (sKa s)=U (sF s) (sFa s) ∧ U (sG s) (sKb s)=U (sF s) (sFb s)) ∧
      fstep (zS0 fc s) (zf s) (uS fc s) (U (sG s) (sKa s)) (U (sG s) (sKb s))=U (sG s) (sKc s)) :
    ∃ α β : Point Rat, ∀ g, g∈ss.map sG → ∀ k, k<3 →
      U g k=add (fieldRun fc zf ss zeroF g k) (caff α β (cpt fc g k)) := by
  let p := cpt fc root 0
  let q := cpt fc root 1
  let α := caffA p q (U root 0) (U root 1)
  let β := caffB p q (U root 0) (U root 1)
  let V := wGaugeSub fc U α β
  have hc := caff_two p q (U root 0) (U root 1) hroot
  have h0 : V root 0=(0,0) := by
    change sub (U root 0) (caff α β p)=_
    rw [hc.1,w_sub_self]
  have h1 : V root 1=(0,0) := by
    change sub (U root 1) (caff α β q)=_
    rw [hc.2,w_sub_self]
  have hcheck (s : Step) (hm : s∈ss) : stepWitness fc zf V s=true := by
    obtain ⟨hka,hkb,hne,hu,hr,he,hstep⟩ := hs s hm
    apply w_gauge_step fc zf U α β s hka hkb hne hu _ _ hstep
    · by_cases hp : sG s=sF s
      · obtain ⟨hg,ha,_⟩ := hr hp
        simpa only [hingeA,hp,ite_true,hp.symm.trans hg,ha] using h0.symm
      · obtain ⟨hi,_,hU,_⟩ := he hp
        have hP : cpt fc (sG s) (sKa s)=cpt fc (sF s) (sFa s) := congrArg (fun k => toQ (FlatSep.pt k)) hi
        simp only [hingeA,hp,ite_false,wGaugeSub,hP,hU]
    · by_cases hp : sG s=sF s
      · obtain ⟨hg,_,hb⟩ := hr hp
        simpa only [hingeB,hp,ite_true,hp.symm.trans hg,hb] using h1.symm
      · obtain ⟨_,hi,_,hU⟩ := he hp
        have hP : cpt fc (sG s) (sKb s)=cpt fc (sF s) (sFb s) := congrArg (fun k => toQ (FlatSep.pt k)) hi
        simp only [hingeB,hp,ite_false,wGaugeSub,hP,hU]
  refine ⟨α,β,?_⟩
  intro g hg k hk
  rw [fieldRun_of_witness fc zf V ss hr hcheck g k hg hk]
  exact (w_add_back (U g k) (caff α β (cpt fc g k))).symm

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_gauge_run
