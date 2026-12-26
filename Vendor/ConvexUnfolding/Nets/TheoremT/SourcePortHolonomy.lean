module

public import ConvexUnfolding.Nets.TheoremT.SourceComponents
public import ConvexUnfolding.Nets.TheoremT.SourceHolonomyAlgebra

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Exact source port holonomy from the capped disk

The source sums and moments determine the literal `Ext.sourcePhases` of the
three rigid root-edge extensions. This theorem derives the port-holonomy
identities by boundary cancellation; they are not additional hypotheses.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped

open Lean.Grind ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open Hol MC
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase

attribute [local simp] Rat.add_zero Rat.zero_add

def edgeRigid (pos : Nat → Q2) (u : Nat → Nat → Q2) (F z w : Nat) (p : Q2) : Q2 :=
  add (u F z) (smul (rotOf pos u F z w) (J (sub p (pos z))))

theorem sigS_edgeRigid (pos : Nat → Q2) (u : Nat → Nat → Q2)
    (F z w : Nat) (e p : Q2) :
    sigS pos u e p F z w=det e (edgeRigid pos u F z w p) := by
  unfold sigS edgeRigid det dot add smul J sub
  grind

theorem edgeRigid_reverse (pos : Nat → Q2) (u : Nat → Nat → Q2)
    (F z w : Nat) (hs : sq (sub (pos w) (pos z))≠0)
    (hd : dot (sub (pos w) (pos z)) (sub (u F w) (u F z))=0) (p : Q2) :
    edgeRigid pos u F w z p=edgeRigid pos u F z w p := by
  have h := perp_eq (sub (pos w) (pos z)) (sub (u F w) (u F z)) hs hd
  change sub (u F w) (u F z)=smul (rotOf pos u F z w) (J (sub (pos w) (pos z))) at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  unfold edgeRigid
  rw [rotOf_symm pos u F z w]
  apply Prod.ext <;> simp only [add,sub,smul,J] at hx hy ⊢ <;> grind

def port (N : Nat) (pos : Nat → Q2) (u : Nat → Nat → Q2) (i : Nat) (p : Q2) : Q2 :=
  if i=0 then edgeRigid pos u (2*N) 0 1 p
  else if i=1 then edgeRigid pos u 1 2 1 p
  else edgeRigid pos u 0 0 2 p

theorem cap_sig_zero (N : Nat) (pos : Nat → Q2) (u : Nat → Nat → Q2)
    (hcap : ∀ z, u (2*N+1) z=(0,0)) (z w : Nat) (e p : Q2) :
    sigS pos u e p (2*N+1) z w=0 := by
  unfold sigS rotOf
  rw [hcap z,hcap w]
  simp only [det,sub,Rat.sub_self,Rat.mul_zero,Rat.div_def,Rat.zero_mul]
  grind

theorem root_zero_boundary_port (N : Nat) (pos : Nat → Q2) (u : Nat → Nat → Q2)
    (hcap : ∀ z, u (2*N+1) z=(0,0)) (e p : Q2) :
    Phi pos u (lf N) e p 0 1+Phi pos u (lf N) e p 0 2=
      det e (sub (port N pos u 2 p) (port N pos u 0 p)) := by
  obtain ⟨h01,h10,h12,h21,h20,h02⟩ := outer_faces N
  unfold Phi
  rw [h10,h01,h20,h02,cap_sig_zero N pos u hcap,cap_sig_zero N pos u hcap,
    sigS_edgeRigid,sigS_edgeRigid]
  simp only [port,show ¬(2:Nat)=0 by decide,show ¬(2:Nat)=1 by decide,ite_false,ite_true]
  unfold det sub
  grind

theorem root_two_boundary_port (N : Nat) (pos : Nat → Q2) (u : Nat → Nat → Q2)
    (hcap : ∀ z, u (2*N+1) z=(0,0))
    (h02 : EdgeCompat pos u (lf N) 0 2) (e p : Q2) :
    Phi pos u (lf N) e p 2 0+Phi pos u (lf N) e p 2 1=
      det e (sub (port N pos u 1 p) (port N pos u 2 p)) := by
  obtain ⟨h01,h10,h12,h21,h20,h02f⟩ := outer_faces N
  have hz : dot (sub (pos 2) (pos 0)) (sub (u 0 2) (u 0 0))=0 := by
    have h := h02.2
    rw [h02f,h20,hcap 2,hcap 0] at h
    simp only [dot,sub,Rat.sub_self,Rat.mul_zero,Rat.add_zero] at h
    exact h.symm
  have hr := edgeRigid_reverse pos u 0 0 2 h02.1 hz p
  unfold Phi
  rw [h02f,h20,h12,h21,cap_sig_zero N pos u hcap,cap_sig_zero N pos u hcap,
    sigS_edgeRigid,sigS_edgeRigid,hr]
  simp only [port,show ¬(1:Nat)=0 by decide,show ¬(2:Nat)=0 by decide,
    show ¬(2:Nat)=1 by decide,ite_false,ite_true]
  unfold det sub
  grind

def curv (N : Nat) (pos : Nat → Q2) (u : Nat → Nat → Q2) (z : Nat) : Rat :=
  kap pos u (lf N) z (nb N z)
def mass (zs : List Nat) (k : Nat → Rat) : Rat := lsum zs k
def moment (zs : List Nat) (pos : Nat → Q2) (k : Nat → Rat) : Q2 :=
  (lsum zs (fun z => k z*(pos z).1),lsum zs (fun z => k z*(pos z).2))

theorem score_moments (zs : List Nat) (pos : Nat → Q2) (k : Nat → Rat) (e p : Q2) :
    lsum zs (fun z => k z*dot e (sub p (pos z)))=
      mass zs k*dot e p-dot e (moment zs pos k) := by
  induction zs with
  | nil => simp only [lsum,mass,moment,dot,Rat.zero_mul,Rat.mul_zero]; grind
  | cons a zs ih =>
    simp only [mass,moment,lsum_cons] at *
    simp only [dot,sub] at *
    grind

theorem component_score (N : Nat) (o : List Nat) (c : Nat)
    (pos : Nat → Q2) (u : Nat → Nat → Q2) (e p : Q2) :
    qS pos u (lf N) (nb N) (component N o c) e p=
      curv N pos u c*dot e (sub p (pos c))+
      (mass (selected N o c) (curv N pos u)*dot e p-
        dot e (moment (selected N o c) pos (curv N pos u))) := by
  unfold qS component
  rw [lsum_cons]
  change curv N pos u c*dot e (sub p (pos c))+
    lsum (selected N o c) (fun z => curv N pos u z*dot e (sub p (pos z)))=_
  rw [score_moments]

theorem selected_two_sum_zero (N : Nat) (o : List Nat)
    (hno2 : ∀ z, src N z → ownM o z≠2) (b : Nat → Rat) :
    lsum (selected N o 2) b=0 := by
  rw [lsum_congr _ _ (fun _ => 0) (by
    intro z hz
    obtain ⟨hs,ho⟩ := (selected_mem N o 2 z).mp hz
    exact False.elim (hno2 z hs ho)),lsum_zero]

theorem component_two_score (N : Nat) (o : List Nat)
    (hno2 : ∀ z, src N z → ownM o z≠2)
    (pos : Nat → Q2) (u : Nat → Nat → Q2) (e p : Q2) :
    qS pos u (lf N) (nb N) (component N o 2) e p=
      curv N pos u 2*dot e (sub p (pos 2)) := by
  unfold qS component
  rw [lsum_cons,selected_two_sum_zero N o hno2,Rat.add_zero]
  rfl

theorem total_loss_scores (N : Nat) (hN : 0<N) (pos : Nat → Q2) (u : Nat → Nat → Q2)
    (hint : ∀ z ∈ vertices N, ∀ w ∈ nb N z, EdgeCompat pos u (lf N) z w) (e p : Q2) :
    (-curv N pos u 0)*dot e (sub p (pos 0))+(-curv N pos u 1)*dot e (sub p (pos 1))+
      (-curv N pos u 2)*dot e (sub p (pos 2))=
      mass (sources N) (curv N pos u)*dot e p-dot e (moment (sources N) pos (curv N pos u)) := by
  have h := capped_total_zero N hN pos u hint e p
  unfold qS vertices at h
  simp only [lsum_cons] at h
  change curv N pos u 0*dot e (sub p (pos 0))+
    (curv N pos u 1*dot e (sub p (pos 1))+
    (curv N pos u 2*dot e (sub p (pos 2))+
    lsum (sources N) (fun z => curv N pos u z*dot e (sub p (pos z)))))=0 at h
  rw [score_moments] at h
  grind

theorem vector_of_det_scores (v a : Q2) (h : ∀ e, det e v=dot e a) : v=J a := by
  have hx := h (0,1)
  have hy := h (1,0)
  apply Prod.ext <;> simp only [det,dot,J] at hx hy ⊢ <;> grind

theorem ports_sourcePhases (N : Nat) (hN : 0<N) (mask : List Bool) (o : List Nat)
    (hcut : ThreeRootCut N (srcPart (3*N) (srcPos N) mask))
    (hown : IsOwnerWord N (srcPart (3*N) (srcPos N) mask) o)
    (hno2 : ∀ z, src N z → ownM o z≠2)
    (pos : Nat → Q2) (u : Nat → Nat → Q2)
    (hd : det2 (sub2 (pos 1) (pos 0)) (sub2 (pos 2) (pos 0))≠0)
    (hcap : ∀ z, u (2*N+1) z=(0,0))
    (hglue : ∀ z ∈ vertices N, ∀ w ∈ nb N z, (src N z ∨ src N w) →
      ¬Kmask N mask z w →
      u (lf N z w) z=u (lf N w z) z ∧ u (lf N z w) w=u (lf N w z) w)
    (hint : ∀ z ∈ vertices N, ∀ w ∈ nb N z, EdgeCompat pos u (lf N) z w) :
    ∀ i, i<3 → ∀ p,
      sub2 (port N pos u i p) (port N pos u 2 p)=
        phaseAt ((sourcePhases pos
          (mass (selected N o 0) (curv N pos u)) (mass (sources N) (curv N pos u))
          (moment (selected N o 0) pos (curv N pos u)).1
          (moment (selected N o 0) pos (curv N pos u)).2
          (moment (sources N) pos (curv N pos u)).1
          (moment (sources N) pos (curv N pos u)).2).getD i (0,(0,0))) p := by
  have hloss := total_loss_scores N hN pos u hint
  have h20 : ∀ p, sub2 (port N pos u 2 p) (port N pos u 0 p)=
      J2 (sub2 (scale2 (-curv N pos u 0) (sub2 p (pos 0)))
        (sub2 (scale2 (mass (selected N o 0) (curv N pos u)) p)
          (moment (selected N o 0) pos (curv N pos u)))) := by
    intro p
    apply vector_of_det_scores
    intro e
    have h := component_two_boundary N hN mask o hcut hown pos u hglue hint
      0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e p
    rw [root_zero_boundary_port N pos u hcap,component_score] at h
    change det e (sub (port N pos u 2 p) (port N pos u 0 p))=_
    rw [h]
    unfold dot sub sub2 scale2
    grind
  have h12 : ∀ p, sub2 (port N pos u 1 p) (port N pos u 2 p)=
      scale2 (-curv N pos u 2) (J2 (sub2 p (pos 2))) := by
    intro p
    have hzv : 0 ∈ vertices N := (vertices_mem N 0).mpr (Or.inl (by decide))
    have h02 : 2 ∈ nb N 0 := by simp [nb]
    have hzero := hint 0 hzv 2 h02
    have hv : sub2 (port N pos u 1 p) (port N pos u 2 p)=
        J (smul (-curv N pos u 2) (sub p (pos 2))) := by
      apply vector_of_det_scores
      intro e
      have h := component_two_boundary N hN mask o hcut hown pos u hglue hint
        2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) e p
      rw [root_two_boundary_port N pos u hcap hzero,component_two_score N o hno2] at h
      change det e (sub (port N pos u 1 p) (port N pos u 2 p))=_
      rw [h]
      unfold dot smul
      grind
    rw [hv]
    apply Prod.ext <;> simp only [J,J2,smul,scale2,sub,sub2] <;> grind
  exact phases_from_holonomy pos hd (port N pos u)
    (-curv N pos u 0) (-curv N pos u 1) (-curv N pos u 2)
    (mass (selected N o 0) (curv N pos u)) (mass (sources N) (curv N pos u))
    (moment (selected N o 0) pos (curv N pos u)) (moment (sources N) pos (curv N pos u))
    hloss h20 h12

#print axioms edgeRigid_reverse
#print axioms total_loss_scores
#print axioms ports_sourcePhases
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped
