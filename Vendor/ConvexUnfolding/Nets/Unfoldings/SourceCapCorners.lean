module

public import ConvexUnfolding.Nets.Unfoldings.SourceStarGlue
public import ConvexUnfolding.Nets.TheoremT.SourceCapExtension

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Literal source corners on the boundary of the formal cap
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
  ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionJ.TheoremT.SourcePhase
  ConvexUnfolding.SectionG.SourcePatchLabels
open Capped

theorem capped_source_vertex_corners (N z : Nat) (hz : src N z) (w : Nat)
    (hw : w∈nb N z) (F : Nat) (hF : F=lf N z w ∨ F=lf N w z) :
    ∃ a b : Fin 3, a≠b ∧ SourceFlat.label N F a=z ∧ SourceFlat.label N F b=w := by
  have he : z=285+(z-285) := by unfold src at hz; omega
  have hnbs : w∈DS.nbS N z := by
    simpa only [nb,show ¬z=0 by unfold src at hz; omega,
      show ¬z=1 by unfold src at hz; omega,show ¬z=2 by unfold src at hz; omega,ite_false] using hw
  rw [he] at hnbs hF ⊢
  obtain ⟨a,b,c,d,hab,hcd,ha,hb,hc,hd⟩ := source_neighbor_corners N (capRest N) (z-285)
    (by unfold src at hz; omega) w hnbs
  rcases hF with hF|hF
  · rw [hF]
    refine ⟨a,b,hab,?_,?_⟩
    · simpa only [lf] using ha
    · simpa only [lf] using hb
  · rw [hF]
    refine ⟨c,d,hcd,?_,?_⟩
    · simpa only [lf] using hc
    · simpa only [lf] using hd

theorem capped_root_edge_corners (N : Nat) (hN : 0<N) (z w : Nat)
    (hz : z<3) (hw : w<3) (hne : z≠w) (F : Nat)
    (hF : F=lf N z w ∨ F=lf N w z) (hFs : F≤2*N) :
    ∃ a b : Fin 3, a≠b ∧ SourceFlat.label N F a=z ∧ SourceFlat.label N F b=w := by
  have hz' : z=0 ∨ z=1 ∨ z=2 := by omega
  have hw' : w=0 ∨ w=1 ∨ w=2 := by omega
  rcases hz' with rfl|rfl|rfl <;> rcases hw' with rfl|rfl|rfl
  all_goals first | exact False.elim (hne rfl) | skip
  all_goals simp [lf,DS.lfP,capRest] at hF
  all_goals rcases hF with hF|hF
  all_goals first | omega | subst F
  all_goals
    solve
    | (refine ⟨0,1,by decide,?_,?_⟩ <;>
       simp [SourceFlat.label,SourceFlat.gen_base N hN,Labels.labelAt])
    | (refine ⟨1,0,by decide,?_,?_⟩ <;>
       simp [SourceFlat.label,SourceFlat.gen_base N hN,Labels.labelAt])
    | (refine ⟨0,1,by decide,?_,?_⟩ <;>
       simp [SourceFlat.label,gen,show N≠0 by omega,show 0≠2*N by omega,
         show 1≠2*N by omega,SourceFlat.prevLabel,Labels.labelAt])
    | (refine ⟨1,0,by decide,?_,?_⟩ <;>
       simp [SourceFlat.label,gen,show N≠0 by omega,show 0≠2*N by omega,
         show 1≠2*N by omega,SourceFlat.prevLabel,Labels.labelAt])

theorem capped_source_edge_corners (N : Nat) (hN : 0<N) (z : Nat) (hz : z∈vertices N)
    (w : Nat) (hw : w∈nb N z) (F : Nat) (hF : F=lf N z w ∨ F=lf N w z)
    (hFs : F≤2*N) :
    ∃ a b : Fin 3, a≠b ∧ SourceFlat.label N F a=z ∧ SourceFlat.label N F b=w := by
  by_cases hs : src N z
  · exact capped_source_vertex_corners N z hs w hw F hF
  have hwv := nb_closed N hN z w hz hw
  by_cases ht : src N w
  · obtain ⟨a,b,hab,ha,hb⟩ := capped_source_vertex_corners N w ht z
      (nb_symmetric N hN z w hz hwv hw) F (hF.elim Or.inr Or.inl)
    exact ⟨b,a,Ne.symm hab,hb,ha⟩
  · have hzr := ((vertices_mem N z).mp hz).resolve_right hs
    have hwr := ((vertices_mem N w).mp hwv).resolve_right ht
    have hne : z≠w := by
      have ha := (nb_mem N hN z w hz).mp hw
      unfold Adj src at ha
      omega
    exact capped_root_edge_corners N hN z w hzr hwr hne F hF hFs

theorem capped_source_edge_strain (N : Nat) (hN : 0<N) (P : Nat → Point Rat)
    (H : Nat → Rat) (V : Nat → Fin 3 → Point Rat)
    (hs : ConvexUnfolding.SectionI.TheoremT.FieldStrain (2*N+1) (SourceFlat.face N P)
      (fun f k => H (SourceFlat.label N f k)) 0 V)
    (z : Nat) (hz : z∈vertices N) (w : Nat) (hw : w∈nb N z)
    (F : Nat) (hF : F=lf N z w ∨ F=lf N w z) (hFs : F≤2*N) :
    2*dot (sub (P w) (P z)) (sub (sourceU N V F w) (sourceU N V F z))=(H w-H z)*(H w-H z) := by
  obtain ⟨a,b,_,ha,hb⟩ := capped_source_edge_corners N hN z hz w hw F hF hFs
  have hva := sourceU_corner N hN V F hFs a
  have hvb := sourceU_corner N hN V F hFs b
  rw [ha] at hva
  rw [hb] at hvb
  have hh := hs F (by omega) a b
  simpa only [SourceFlat.corner_face,ha,hb,hva,hvb,Rat.zero_mul,Rat.add_zero] using hh

#print axioms capped_source_edge_corners
#print axioms capped_source_edge_strain
end ConvexUnfolding.SectionJ.Development
