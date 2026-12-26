module

public import ConvexUnfolding.Nets.TheoremT.ExteriorEdgeDirection

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact enumeration of tight signed axes and uniqueness on a full edge
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorOverlap

def SupportsDir (s t : Triangle Rat) (d : Q2) : Prop :=
  ∀ x∈corners3 s, ∀ y∈corners3 t, 0≤det2 d (sub2 y x)

theorem supports_dir_iff (s t : Triangle Rat) (d : Q2) :
    SupportsDir s t d ↔ Supports s t (-d.2) d.1 := by
  constructor <;> intro h x hx y hy <;> have hh := h x hx y hy <;>
    unfold det2 sub2 projection at * <;> grind

theorem supported_axis_mem (s t : Triangle Rat) (p : Q2) (hp : p∈corners3 s ∧ p∈corners3 t)
    (L : List Q2) (hL : L∈[corners3 s,corners3 t]) (k : Nat) (hk : k∈[0,1,2])
    (sg : Rat) (hsg : sg∈[-1,1]) (hd : SupportsDir s t (scale2 sg (edgeDir L k))) :
    scale2 sg (edgeDir L k)∈axisDirections (corners3 s) (corners3 t) := by
  let e := edgeDir L k
  let l := (corners3 s).flatMap (fun x => (corners3 t).map (fun y => sg*det2 e (sub2 y x)))
  have hc : (scale2 sg e,minL l)∈axisCandidates (corners3 s) (corners3 t) :=
    List.mem_flatMap.mpr ⟨L,hL,List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨sg,hsg,rfl⟩⟩⟩
  have hzero : (0:Rat)∈l := List.mem_flatMap.mpr ⟨p,hp.1,List.mem_map.mpr
    ⟨p,hp.2,by unfold det2 sub2; grind⟩⟩
  have hle : minL l≤0 := (fold_min_bounds l (l.headD 0)).2 0 hzero
  have hm := SectionJ.Canonical.minL_mem l (fun he => List.not_mem_nil (he ▸ hzero))
  obtain ⟨x,hx,hm'⟩ := List.mem_flatMap.mp hm
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hm'
  have hge : 0≤minL l := by
    rw [←he]
    have hh : 0≤det2 (scale2 sg e) (sub2 y x) := hd x hx y hy
    unfold det2 scale2 at hh
    unfold det2
    grind
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hc,decide_eq_true (by change minL l=0; grind)⟩,rfl⟩

theorem common_axis_parallel (s t : Triangle Rat) (p r d : Q2) (h : SupportsDir s t d)
    (hp : p∈corners3 s ∧ p∈corners3 t) (hr : r∈corners3 s ∧ r∈corners3 t) :
    det2 d (sub2 r p)=0 := by
  have h1 := h p hp.1 r hr.2
  have h2 := h r hr.1 p hp.2
  unfold det2 sub2 at *
  grind

theorem not_opposite_support (s t : Triangle Rat) (hs : Counterclockwise s)
    (p d : Q2) (hp : p∈corners3 t) (hd : d.1≠0 ∨ d.2≠0)
    (h : SupportsDir s t d) (h' : SupportsDir s t (scale2 (-1) d)) : False := by
  let u := -d.2
  let v := d.1
  have same (z : Q2) (hz : z∈corners3 s) : projection u v z=projection u v p := by
    have h1 := h z hz p hp
    have h2 := h' z hz p hp
    unfold projection u v
    unfold scale2 det2 sub2 at h1 h2
    grind
  have hab := (same s.a (by simp [corners3])).trans (same s.b (by simp [corners3])).symm
  have hac := (same s.a (by simp [corners3])).trans (same s.c (by simp [corners3])).symm
  have hn : u≠0 ∨ v≠0 := by unfold u v; grind
  exact (Rat.ne_of_gt hs) (projection_parallel u v hn _ _ _ _ hab hac)

theorem common_edge_axes_equal (s t : Triangle Rat) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (p r : Q2) (hp : p∈corners3 s ∧ p∈corners3 t) (hr : r∈corners3 s ∧ r∈corners3 t)
    (hne : p≠r) (d d' : Q2) (hd : d∈axisDirections (corners3 s) (corners3 t))
    (hd' : d'∈axisDirections (corners3 s) (corners3 t)) : d=d' := by
  obtain ⟨hn,h⟩ := axis_support s t hs ht d hd
  have h' := (axis_support s t hs ht d' hd').2
  have h1 := (supports_dir_iff s t d).mpr h
  have h2 := (supports_dir_iff s t d').mpr h'
  obtain ⟨a,ha,ea⟩ := full_axis_direction s t hs ht p r d hp hr hne hd (common_axis_parallel s t p r d h1 hp hr)
  obtain ⟨b,hb,eb⟩ := full_axis_direction s t hs ht p r d' hp hr hne hd' (common_axis_parallel s t p r d' h2 hp hr)
  by_cases he : a=b
  · rw [ea,eb,he]
  · have eo : d'=scale2 (-1) d := by
      rw [ea,eb]
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | apply Prod.ext <;> unfold scale2 <;> grind
    rw [eo] at h2
    exact False.elim (not_opposite_support s t hs p d hp.2 (by grind) h1 h2)

#print axioms supported_axis_mem
#print axioms common_edge_axes_equal
end ConvexUnfolding.SectionK.ExteriorSAT
