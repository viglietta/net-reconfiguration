module

public import ConvexUnfolding.Nets.TheoremT.SourceCappedDisk
public import ConvexUnfolding.Nets.Fibers.MaskCuts

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Capped source components and the two boundary edges

The inherited three-root cut and owner word force every source edge joining
different owners to be retained. Consequently the generic boundary identity
has exactly the two root edges as exceptions. No acceptance hypothesis is used.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped

open Lean.Grind ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open Hol MC
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase

attribute [local simp] Rat.add_zero Rat.zero_add

def selected (N : Nat) (o : List Nat) (c : Nat) : List Nat :=
  (sources N).filter (fun z => decide (ownM o z=c))
def component (N : Nat) (o : List Nat) (c : Nat) : List Nat := c::selected N o c

theorem selected_mem (N : Nat) (o : List Nat) (c z : Nat) :
    z ∈ selected N o c ↔ src N z ∧ ownM o z=c := by
  simp only [selected,List.mem_filter,sources_mem,decide_eq_true_iff]

theorem component_mem (N : Nat) (o : List Nat) (c z : Nat) (hc : c<3) :
    z ∈ component N o c ↔ z ∈ vertices N ∧ ownM o z=c := by
  simp only [component,List.mem_cons,selected_mem,vertices_mem]
  unfold ownM src
  by_cases hz : z<285
  · simp only [hz,ite_true]
    constructor <;> intro h <;> omega
  · simp only [hz,ite_false]
    constructor <;> intro h <;> omega

theorem component_nodup (N : Nat) (o : List Nat) (c : Nat) (hc : c<3) :
    (component N o c).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro h
    have hs := (selected_mem N o c c).mp h
    unfold src at hs
    omega
  · exact (sources_nodup N).filter _

theorem root_in_component (N : Nat) (o : List Nat) (c : Nat) :
    c ∈ component N o c := List.mem_cons_self

theorem other_root_not_component (N : Nat) (o : List Nat) (c r : Nat)
    (hr : r<3) (hcr : r≠c) : r ∉ component N o c := by
  intro h
  simp only [component,List.mem_cons,selected_mem] at h
  unfold src at h
  omega

/-- Actual retained-edge gluing is sufficient at every boundary edge of an
owner component except the two outer root edges. -/
theorem component_crossing_glued (N : Nat) (hN : 0<N) (mask : List Bool) (o : List Nat)
    (hcut : ThreeRootCut N (srcPart (3*N) (srcPos N) mask))
    (hown : IsOwnerWord N (srcPart (3*N) (srcPos N) mask) o)
    (u : Nat → Nat → Point Rat)
    (hglue : ∀ z ∈ vertices N, ∀ w ∈ nb N z, (src N z ∨ src N w) →
      ¬Kmask N mask z w →
      u (lf N z w) z=u (lf N w z) z ∧ u (lf N z w) w=u (lf N w z) w)
    (c : Nat) (hc : c<3) (z : Nat) (hz : z ∈ component N o c)
    (w : Nat) (hw : w ∈ nb N z) (hout : w ∉ component N o c)
    (hnroot : ¬(z<3 ∧ w<3)) :
    u (lf N z w) z=u (lf N w z) z ∧ u (lf N z w) w=u (lf N w z) w := by
  obtain ⟨hzv,hzc⟩ := (component_mem N o c z hc).mp hz
  have hwv := nb_closed N hN z w hzv hw
  have hsrc : src N z ∨ src N w := by
    have hz' := (vertices_mem N z).mp hzv
    have hw' := (vertices_mem N w).mp hwv
    grind
  apply hglue z hzv w hw hsrc
  intro hk
  have he : MC.SrcEdge N z w := MC.cut_at_source N mask z w hk hsrc
  have ho := MC.owner_of_cut N mask o hcut hown z w hk he
  apply hout
  exact (component_mem N o c w hc).mpr ⟨hwv,ho.symm.trans hzc⟩

theorem component_two_boundary (N : Nat) (hN : 0<N) (mask : List Bool) (o : List Nat)
    (hcut : ThreeRootCut N (srcPart (3*N) (srcPos N) mask))
    (hown : IsOwnerWord N (srcPart (3*N) (srcPos N) mask) o)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (hglue : ∀ z ∈ vertices N, ∀ w ∈ nb N z, (src N z ∨ src N w) →
      ¬Kmask N mask z w →
      u (lf N z w) z=u (lf N w z) z ∧ u (lf N z w) w=u (lf N w z) w)
    (hint : ∀ z ∈ vertices N, ∀ w ∈ nb N z, EdgeCompat pos u (lf N) z w)
    (c y v : Nat) (hc : c<3) (hy : y<3) (hv : v<3)
    (hcy : c≠y) (hcv : c≠v) (hyv : y≠v)
    (e p : Point Rat) :
    Phi pos u (lf N) e p c y+Phi pos u (lf N) e p c v=
      -qS pos u (lf N) (nb N) (component N o c) e p := by
  have hsub : ∀ z ∈ component N o c, z ∈ vertices N :=
    fun z hz => ((component_mem N o c z hc).mp hz).1
  have hcvtx : c ∈ vertices N := (vertices_mem N c).mpr (Or.inl hc)
  have hcy' : y ∈ nb N c := (nb_mem N hN c y hcvtx).mpr (Or.inl ⟨hc,hy,hcy⟩)
  have hcv' : v ∈ nb N c := (nb_mem N hN c v hcvtx).mpr (Or.inl ⟨hc,hv,hcv⟩)
  apply two_boundary_holonomy pos u (lf N) (component N o c) (component_nodup N o c hc) (nb N)
    (fun z hz => nb_nodup N z (hsub z hz))
    (fun z hz => face_balance N hN z (hsub z hz))
    (fun z hz w hw h => nb_symmetric N hN z w (hsub z hz) (hsub w hw) h)
    c y v (root_in_component N o c)
    (other_root_not_component N o c y hy (Ne.symm hcy))
    (other_root_not_component N o c v hv (Ne.symm hcv)) hyv hcy' hcv'
    ?_ (fun z hz w hw _ => hint z (hsub z hz) w hw) e p
  intro z hz w hw hout hex
  apply component_crossing_glued N hN mask o hcut hown u hglue c hc z hz w hw hout
  intro hroot
  have hz' := (component_mem N o c z hc).mp hz
  have he : z=c := by
    have hc' := hz'.2
    unfold ownM at hc'
    rw [if_pos (show z<285 by omega)] at hc'
    exact hc'
  have hne : w≠c := fun h => hout (h ▸ root_in_component N o c)
  apply hex
  exact ⟨he,by omega⟩

theorem capped_total_zero (N : Nat) (hN : 0<N)
    (pos : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (hint : ∀ z ∈ vertices N, ∀ w ∈ nb N z, EdgeCompat pos u (lf N) z w)
    (e p : Point Rat) : qS pos u (lf N) (nb N) (vertices N) e p=0 := by
  exact closed_holonomy pos u (lf N) (vertices N) (vertices_nodup N) (nb N)
    (fun z hz => nb_nodup N z hz) (face_balance N hN)
    (fun z hz w hw h => nb_symmetric N hN z w hz hw h)
    (fun z hz w hw => nb_closed N hN z w hz hw)
    (fun z hz w hw _ => hint z hz w hw) e p

#print axioms component_crossing_glued
#print axioms component_two_boundary
#print axioms capped_total_zero
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.Capped
