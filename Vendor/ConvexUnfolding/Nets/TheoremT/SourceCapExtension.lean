module

public import ConvexUnfolding.Nets.TheoremT.SourcePortHolonomy

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The formal zero cap is constructed from the actual source strain

No separate capped-field witness is required. Source edge strain and zero root
heights give all capped compatibility conditions. Source curvatures and the
three root-edge motions are unchanged by adding the formal zero field.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped

open Lean.Grind ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open Hol MC

def cappedField (N : Nat) (u : Nat → Nat → Q2) (F z : Nat) : Q2 :=
  if F=2*N+1 then (0,0) else u F z

theorem cappedField_source (N : Nat) (u : Nat → Nat → Q2) (F : Nat) (hF : F≤2*N) (z : Nat) :
    cappedField N u F z=u F z := by
  have hn : F≠2*N+1 := by omega
  simp only [cappedField,hn,ite_false]

theorem source_neighbor_faces (N z : Nat) (hz : src N z) (w : Nat) (hw : w∈nb N z) :
    lf N z w≤2*N ∧ lf N w z≤2*N := by
  have h0 : z≠0 := by unfold src at hz; omega
  have h1 : z≠1 := by unfold src at hz; omega
  have h2 : z≠2 := by unfold src at hz; omega
  have he : z=285+(z-285) := by unfold src at hz; omega
  simp only [nb,h0,h1,h2,ite_false] at hw
  rw [he] at hw ⊢
  exact DS.lfP_src_face N (capRest N) (z-285) (by unfold src at hz; omega) w hw

theorem source_edge_faces (N : Nat) (hN : 0<N) (z : Nat) (hz : z∈vertices N)
    (w : Nat) (hw : w∈nb N z) (hs : src N z ∨ src N w) :
    lf N z w≤2*N ∧ lf N w z≤2*N := by
  rcases hs with hs|hs
  · exact source_neighbor_faces N z hs w hw
  · have hb := source_neighbor_faces N w hs z
      (nb_symmetric N hN z w hz (nb_closed N hN z w hz hw) hw)
    exact ⟨hb.2,hb.1⟩

theorem root_face_bound (N z w : Nat) (hz : z<3) (hw : w<3) : lf N z w≤2*N+1 := by
  have hz' : ¬(285≤z ∧ z<285+N) := by omega
  have hw' : ¬(285≤w ∧ w<285+N) := by omega
  simp only [lf,DS.lfP,hz',hw',ite_false,capRest]
  repeat' split
  all_goals omega

theorem neighbor_face_bounds (N : Nat) (hN : 0<N) (z : Nat) (hz : z∈vertices N)
    (w : Nat) (hw : w∈nb N z) : lf N z w≤2*N+1 ∧ lf N w z≤2*N+1 := by
  have hv := nb_closed N hN z w hz hw
  rcases (vertices_mem N z).mp hz with hz'|hz'
  · rcases (vertices_mem N w).mp hv with hw'|hw'
    · exact ⟨root_face_bound N z w hz' hw',root_face_bound N w z hw' hz'⟩
    · have h := source_edge_faces N hN z hz w hw (Or.inr hw')
      omega
  · have h := source_neighbor_faces N z hz' w hw
    omega

theorem cap_edge_roots (N : Nat) (hN : 0<N) (z : Nat) (hz : z∈vertices N)
    (w : Nat) (hw : w∈nb N z) (F : Nat) (hF : F=lf N z w ∨ F=lf N w z)
    (hcap : F=2*N+1) : z<3 ∧ w<3 := by
  have hv := nb_closed N hN z w hz hw
  by_cases hz' : z<3
  · by_cases hw' : w<3
    · exact ⟨hz',hw'⟩
    · have hs := ((vertices_mem N w).mp hv).resolve_left hw'
      have hb := source_edge_faces N hN z hz w hw (Or.inr hs)
      omega
  · have hs := ((vertices_mem N z).mp hz).resolve_left hz'
    have hb := source_neighbor_faces N z hs w hw
    omega

theorem capped_edge_strain (N : Nat) (hN : 0<N) (pos : Nat → Q2)
    (u : Nat → Nat → Q2) (H : Nat → Rat) (hroot : ∀ c, c<3 → H c=0)
    (hstrain : ∀ z∈vertices N, ∀ w∈nb N z, ∀ F,
      (F=lf N z w ∨ F=lf N w z) → F≤2*N →
      2*dot (sub (pos w) (pos z)) (sub (u F w) (u F z))=(H w-H z)*(H w-H z))
    (z : Nat) (hz : z∈vertices N) (w : Nat) (hw : w∈nb N z)
    (F : Nat) (hF : F=lf N z w ∨ F=lf N w z) :
    2*dot (sub (pos w) (pos z)) (sub (cappedField N u F w) (cappedField N u F z))=
      (H w-H z)*(H w-H z) := by
  by_cases hc : F=2*N+1
  · obtain ⟨hz',hw'⟩ := cap_edge_roots N hN z hz w hw F hF hc
    simp only [cappedField,hc,ite_true,hroot z hz',hroot w hw',sub,dot]
    grind
  · have hf : F≤2*N := by
      have hb := neighbor_face_bounds N hN z hz w hw
      omega
    rw [cappedField_source N u F hf w,cappedField_source N u F hf z]
    exact hstrain z hz w hw F hF hf

theorem capped_compatible (N : Nat) (hN : 0<N) (pos : Nat → Q2)
    (u : Nat → Nat → Q2) (H : Nat → Rat) (hroot : ∀ c, c<3 → H c=0)
    (hsq : ∀ z∈vertices N, ∀ w∈nb N z, sq (sub (pos w) (pos z))≠0)
    (hstrain : ∀ z∈vertices N, ∀ w∈nb N z, ∀ F,
      (F=lf N z w ∨ F=lf N w z) → F≤2*N →
      2*dot (sub (pos w) (pos z)) (sub (u F w) (u F z))=(H w-H z)*(H w-H z)) :
    ∀ z∈vertices N, ∀ w∈nb N z, EdgeCompat pos (cappedField N u) (lf N) z w := by
  intro z hz w hw
  exact compat_of_strain pos (cappedField N u) (lf N) H z w (hsq z hz w hw)
    (capped_edge_strain N hN pos u H hroot hstrain z hz w hw _ (Or.inl rfl))
    (capped_edge_strain N hN pos u H hroot hstrain z hz w hw _ (Or.inr rfl))

theorem capped_source_curv (N : Nat) (pos : Nat → Q2) (u : Nat → Nat → Q2)
    (z : Nat) (hz : src N z) : curv N pos (cappedField N u) z=curv N pos u z := by
  unfold curv kap
  apply lsum_congr
  intro w hw
  obtain ⟨ha,hb⟩ := source_neighbor_faces N z hz w hw
  unfold rotOf
  rw [cappedField_source N u _ ha w,cappedField_source N u _ ha z,
    cappedField_source N u _ hb w,cappedField_source N u _ hb z]

theorem capped_edgeRigid (N : Nat) (pos : Nat → Q2) (u : Nat → Nat → Q2)
    (F : Nat) (hF : F≤2*N) (z w : Nat) (p : Q2) :
    edgeRigid pos (cappedField N u) F z w p=edgeRigid pos u F z w p := by
  unfold edgeRigid rotOf
  rw [cappedField_source N u F hF z,cappedField_source N u F hF w]

theorem capped_port (N : Nat) (hN : 0<N) (pos : Nat → Q2) (u : Nat → Nat → Q2)
    (i : Nat) (p : Q2) : port N pos (cappedField N u) i p=port N pos u i p := by
  unfold port
  split
  · exact capped_edgeRigid N pos u (2*N) (by omega) 0 1 p
  · split
    · exact capped_edgeRigid N pos u 1 (by omega) 2 1 p
    · exact capped_edgeRigid N pos u 0 (by omega) 0 2 p

theorem capped_aggregates (N : Nat) (pos : Nat → Q2) (u : Nat → Nat → Q2)
    (zs : List Nat) (hzs : ∀ z∈zs, src N z) :
    mass zs (curv N pos (cappedField N u))=mass zs (curv N pos u) ∧
      moment zs pos (curv N pos (cappedField N u))=moment zs pos (curv N pos u) := by
  constructor
  · apply lsum_congr
    intro z hz
    exact capped_source_curv N pos u z (hzs z hz)
  · apply Prod.ext <;> change lsum zs _=lsum zs _ <;> apply lsum_congr <;>
      intro z hz <;> rw [capped_source_curv N pos u z (hzs z hz)]

/-- Constructive source port theorem: the only field input is the actual
source-face field with its height strain and retained source-edge gluing. -/
theorem source_ports_from_strain (N : Nat) (hN : 0<N) (mask : List Bool) (o : List Nat)
    (hcut : ThreeRootCut N (srcPart (3*N) (srcPos N) mask))
    (hown : IsOwnerWord N (srcPart (3*N) (srcPos N) mask) o)
    (hno2 : ∀ z, src N z → ownM o z≠2)
    (pos : Nat → Q2) (u : Nat → Nat → Q2) (H : Nat → Rat)
    (hd : det2 (sub2 (pos 1) (pos 0)) (sub2 (pos 2) (pos 0))≠0)
    (hroot : ∀ c, c<3 → H c=0)
    (hsq : ∀ z∈vertices N, ∀ w∈nb N z, sq (sub (pos w) (pos z))≠0)
    (hstrain : ∀ z∈vertices N, ∀ w∈nb N z, ∀ F,
      (F=lf N z w ∨ F=lf N w z) → F≤2*N →
      2*dot (sub (pos w) (pos z)) (sub (u F w) (u F z))=(H w-H z)*(H w-H z))
    (hglue : ∀ z∈vertices N, ∀ w∈nb N z, (src N z ∨ src N w) →
      ¬Kmask N mask z w →
      u (lf N z w) z=u (lf N w z) z ∧ u (lf N z w) w=u (lf N w z) w) :
    ∀ i, i<3 → ∀ p, sub2 (port N pos u i p) (port N pos u 2 p)=
      phaseAt ((sourcePhases pos
        (mass (selected N o 0) (curv N pos u)) (mass (sources N) (curv N pos u))
        (moment (selected N o 0) pos (curv N pos u)).1
        (moment (selected N o 0) pos (curv N pos u)).2
        (moment (sources N) pos (curv N pos u)).1
        (moment (sources N) pos (curv N pos u)).2).getD i (0,(0,0))) p := by
  have hc := capped_compatible N hN pos u H hroot hsq hstrain
  have hg : ∀ z∈vertices N, ∀ w∈nb N z, (src N z ∨ src N w) →
      ¬Kmask N mask z w →
      cappedField N u (lf N z w) z=cappedField N u (lf N w z) z ∧
      cappedField N u (lf N z w) w=cappedField N u (lf N w z) w := by
    intro z hz w hw hs hk
    obtain ⟨ha,hb⟩ := source_edge_faces N hN z hz w hw hs
    rw [cappedField_source N u _ ha z,cappedField_source N u _ hb z,
      cappedField_source N u _ ha w,cappedField_source N u _ hb w]
    exact hglue z hz w hw hs hk
  have h := ports_sourcePhases N hN mask o hcut hown hno2 pos (cappedField N u) hd
    (fun _ => by simp only [cappedField,ite_true]) hg hc
  obtain ⟨hsm,hmm⟩ := capped_aggregates N pos u (sources N) (fun z hz => (sources_mem N z).mp hz)
  obtain ⟨hss,hms⟩ := capped_aggregates N pos u (selected N o 0)
    (fun z hz => ((selected_mem N o 0 z).mp hz).1)
  intro i hi p
  have hp := h i hi p
  rw [capped_port N hN pos u i p,capped_port N hN pos u 2 p,hsm,hmm,hss,hms] at hp
  exact hp

#print axioms capped_compatible
#print axioms capped_source_curv
#print axioms source_ports_from_strain
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped
