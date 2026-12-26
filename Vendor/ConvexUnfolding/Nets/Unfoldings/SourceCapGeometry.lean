module

public import ConvexUnfolding.Nets.Unfoldings.SourceCapCorners
public import ConvexUnfolding.Nets.Unfoldings.SourceRootHeights

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Nonzero actual source edges and retained gluing for the cap theorem
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
  ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.MaskAdapter
  ConvexUnfolding.RationalTriangleTransfer
  ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionI
  ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase

theorem capped_nb_source (N z : Nat) (hz : Capped.src N z) : Capped.nb N z=DS.nbS N z := by
  simp only [Capped.nb,show ¬z=0 by unfold Capped.src at hz; omega,
    show ¬z=1 by unfold Capped.src at hz; omega,show ¬z=2 by unfold Capped.src at hz; omega,ite_false]

theorem reference_capped_edges_nonzero (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (href : Con.reference H x=some o) (z : Nat) (hz : z∈Capped.vertices (srcN x))
    (w : Nat) (hw : w∈Capped.nb (srcN x) z) :
    sq (sub (Ext.refP o w) (Ext.refP o z))≠0 := by
  have hN := Val.srcN_pos x src hx
  have hnd : ∀ F, F≤2*srcN x → Nondegenerate (SourceFlat.face (srcN x) (Ext.refP o) F) := by
    intro F hF
    have hp := SourceFlat.reference_source_positive H x src hx o href F hF
    unfold Nondegenerate
    grind
  have hsource : ∀ z, Capped.src (srcN x) z → ∀ w, w∈Capped.nb (srcN x) z →
      sq (sub (Ext.refP o w) (Ext.refP o z))≠0 := by
    intro z hs w hw
    obtain ⟨i,rfl,hi⟩ : ∃ i, z=285+i ∧ i<srcN x := ⟨z-285,by unfold Capped.src at hs; omega,
      by unfold Capped.src at hs; omega⟩
    rw [capped_nb_source _ _ hs] at hw
    exact source_neighbor_sq (srcN x) (Ext.refP o) hnd (Capped.capRest (srcN x)) i hi w hw
  by_cases hs : Capped.src (srcN x) z
  · exact hsource z hs w hw
  have hwv := Capped.nb_closed (srcN x) hN z w hz hw
  by_cases ht : Capped.src (srcN x) w
  · have hh := hsource w ht z (Capped.nb_symmetric (srcN x) hN z w hz hwv hw)
    have he : sq (sub (Ext.refP o w) (Ext.refP o z))=sq (sub (Ext.refP o z) (Ext.refP o w)) := by
      unfold sq dot sub
      grind
    rw [he]
    exact hh
  · have hzr := ((Capped.vertices_mem (srcN x) z).mp hz).resolve_right hs
    have hwr := ((Capped.vertices_mem (srcN x) w).mp hwv).resolve_right ht
    have hne : z≠w := by
      have ha := (Capped.nb_mem (srcN x) hN z w hz).mp hw
      unfold Capped.Adj Capped.src at ha
      omega
    obtain ⟨h0,h1,h2⟩ := SourceFlat.reference_roots H x src hx o href
    have hzr' : z=0 ∨ z=1 ∨ z=2 := by omega
    have hwr' : w=0 ∨ w=1 ∨ w=2 := by omega
    rcases hzr' with rfl|rfl|rfl <;> rcases hwr' with rfl|rfl|rfl
    all_goals first | exact False.elim (hne rfl) | skip
    all_goals simp only [h0,h1,h2]
    all_goals decide +kernel

theorem source_cap_field_glue (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldGlued (Labels.recordInput x mask).length
      (DeterministicTreeChecker.parent (Labels.recordInput x mask))
      (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) U)
    (ord : Nat → Order)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index k)=
        SourceFlat.label (srcN x) f k)
    (s t : Triangle Rat) (z : Nat) (hz : z∈Capped.vertices (srcN x))
    (w : Nat) (hw : w∈Capped.nb (srcN x) z)
    (hs : Capped.src (srcN x) z ∨ Capped.src (srcN x) w)
    (hK : ¬MC.Kmask (srcN x) mask z w) :
    let u := sourceU (srcN x) (sourceFrameField s t x mask ord U)
    u (Capped.lf (srcN x) z w) z=u (Capped.lf (srcN x) w z) z ∧
      u (Capped.lf (srcN x) z w) w=u (Capped.lf (srcN x) w z) w := by
  have hc : ∀ z, Capped.src (srcN x) z → ∀ w, w∈Capped.nb (srcN x) z →
      ¬MC.Kmask (srcN x) mask z w →
      let u := sourceU (srcN x) (sourceFrameField s t x mask ord U)
      u (Capped.lf (srcN x) z w) z=u (Capped.lf (srcN x) w z) z ∧
        u (Capped.lf (srcN x) z w) w=u (Capped.lf (srcN x) w z) w := by
    intro z hs w hw hK
    obtain ⟨i,rfl,hi⟩ : ∃ i, z=285+i ∧ i<srcN x := ⟨z-285,by unfold Capped.src at hs; omega,
      by unfold Capped.src at hs; omega⟩
    rw [capped_nb_source _ _ hs] at hw
    exact source_star_field_glue x src hx mask hr U hU ord hord s t (Capped.capRest (srcN x)) i hi w hw hK
  rcases hs with hs|hs
  · exact hc z hs w hw hK
  · have hwv := Capped.nb_closed (srcN x) (Val.srcN_pos x src hx) z w hz hw
    have hh := hc w hs z (Capped.nb_symmetric (srcN x) (Val.srcN_pos x src hx) z w hz hwv hw)
      (fun h => hK (MC.Kmask_symm (srcN x) mask w z h))
    exact ⟨hh.2.symm,hh.1.symm⟩

#print axioms reference_capped_edges_nonzero
#print axioms source_cap_field_glue
end ConvexUnfolding.SectionJ.Development
