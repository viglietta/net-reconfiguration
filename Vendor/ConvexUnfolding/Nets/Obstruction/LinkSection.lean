module

public import ConvexUnfolding.Nets.Obstruction.SectionPolygon
public import ConvexUnfolding.Nets.Obstruction.PolygonOrdering
public import ConvexUnfolding.Nets.Obstruction.LinkFacets

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A complete oriented section polygon of an actual cyclic link
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.LinkSection

open ConvexUnfolding.BinaryTarget ConvexUnfolding.RationalArea ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI.Val (ori FaceOK StrictTri LinkCycle nxt nxt_lt cycle_face cycle_orientation)
open ConvexUnfolding.SectionI.Strong

theorem faceOK (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (f : FacetLabel) (hf : f∈faceLabels data) : FaceOK (points data) f := by
  let vs := points data
  have hh := (HullEdgeIncidence.meshFromData_decomposition data m hm).1
  have hs := ((hullFacets_membership _ _ hh f).mp hf).2
  have hv := (List.all_eq_true.mp (hullFacets_all_supports _ _ hh)) f hf
  obtain ⟨hab,hbc,hcn⟩ := BodyFacets.label_bounds data m hm f hf
  have hnd := BodyFacets.points_nodup data m hm
  have ne (x : Nat) (hx : x<vs.length) (ha : x≠f.a) (hb : x≠f.b) (hc : x≠f.c) : ori vs f.a f.b f.c x≠0 := by
    intro h
    have z := strictSupport_zero_only vs f hv (pointAt vs x) (pointAt_mem vs x hx) h
    rcases z with k|k|k
    · exact ha (HullEdgeIncidence.pointAt_index_injective vs hnd _ _ hx (by dsimp [vs] at *; omega) k)
    · exact hb (HullEdgeIncidence.pointAt_index_injective vs hnd _ _ hx (by dsimp [vs] at *; omega) k)
    · exact hc (HullEdgeIncidence.pointAt_index_injective vs hnd _ _ hx hcn k)
  refine ⟨hab,hbc,hcn,?_⟩
  simp only [supporting,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true,signs,List.mem_map] at hs
  rcases hs.2 with h|h
  · left; intro x hx ha hb hc
    have h1 := h _ ⟨pointAt vs x,pointAt_mem vs x hx,rfl⟩
    change 0≤ori vs f.a f.b f.c x at h1
    have := ne x hx ha hb hc; grind
  · right; intro x hx ha hb hc
    have h1 := h _ ⟨pointAt vs x,pointAt_mem vs x hx,rfl⟩
    change ori vs f.a f.b f.c x≤0 at h1
    have := ne x hx ha hb hc; grind

/-- Single cyclic extension, including both extra indices used to check the
hinges on either side of the closing edge. -/
def index (cyc : List Nat) (i : Nat) : Nat := cyc.getD (i%cyc.length) 0

theorem index_eq (cyc : List Nat) {i : Nat} (h : i<cyc.length) : index cyc i=cyc.getD i 0 := by
  simp only [index,Nat.mod_eq_of_lt h]

theorem succ_eq (cyc : List Nat) (i : Nat) (hi : i<cyc.length) :
    (i+1)%cyc.length=nxt cyc.length i := by
  unfold nxt
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have e : i+1=cyc.length := by omega
    rw [e,Nat.mod_self]

theorem modulo_distinct (k i : Nat) (hk : 3≤k) (hi : i<k) :
    (i+2)%k≠i ∧ (i+2)%k≠(i+1)%k := by
  by_cases h : i+2<k
  · rw [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show i+1<k by omega)]
    omega
  by_cases h1 : i+1<k
  · have e : i+2=k := by omega
    rw [e,Nat.mod_self,Nat.mod_eq_of_lt h1]
    omega
  · have e1 : i+1=k := by omega
    have e2 : i+2=k+1 := by omega
    rw [e1,e2,Nat.mod_self,Nat.add_mod_left,Nat.mod_eq_of_lt (show 1<k by omega)]
    omega

private theorem flip_positive (x : Rat) (h : ¬0<x) (hz : x≠0) : 0< -x := by grind

theorem ring_orientation (vs : List Q3) (fs : List FacetLabel) (a : Nat) (cyc : List Nat)
    (hf : ∀f, f∈fs → FaceOK vs f) (hc : LinkCycle fs a cyc)
    (n : Q3) (hn : sq3 n=1) (hh : ∀i, i<cyc.length → 0<dot3 n (sub3 (pointAt vs (cyc.getD i 0)) (pointAt vs a))) :
    let V := fun i => pointAt vs (index cyc i)
    let O := pointAt vs a
    (∀i, i<cyc.length → FanCone.signedVolume ⟨O,V i,V (i+1)⟩ (V (i+2))≠0) ∧
      ∃swap : Bool, ∀i j t, i<j → j<t → t<cyc.length →
        0<TriangleSemantics.orient (SectionPolygon.chart swap n O (V i))
          (SectionPolygon.chart swap n O (V j)) (SectionPolygon.chart swap n O (V t)) := by
  let V := fun i => pointAt vs (index cyc i)
  let O := pointAt vs a
  let P := fun i => SectionPolygon.point n O (V i)
  have hk := hc.1
  have hnd := hc.2.1
  obtain ⟨s,hs,hor⟩ := cycle_orientation hf hc
  have side (i j : Nat) (hi : i<cyc.length) (hj : j%cyc.length≠i) (hnj : j%cyc.length≠(i+1)%cyc.length) :
      0<s*FanCone.signedVolume ⟨O,V i,V (i+1)⟩ (V j) := by
    have hq := Nat.mod_lt j (show 0<cyc.length by omega)
    have jface := cycle_face hf hc _ hq
    have ne (u v : Nat) (hu : u<cyc.length) (hv : v<cyc.length) (he : u≠v) :=
      SectionI.Val.getD_ne_of_ne cyc hnd u v hu hv he
    have h := hor i hi (index cyc j) jface.2.2.1 (Ne.symm jface.2.2.2.2.1)
      (ne _ _ hq hi hj) (by rw [←succ_eq cyc i hi]; exact ne _ _ hq (Nat.mod_lt _ (by omega)) hnj)
    change 0<s*ori vs a (index cyc i) (index cyc (i+1)) (index cyc j)
    rw [index_eq cyc hi,show index cyc (i+1)=cyc.getD (nxt cyc.length i) 0 by unfold index; rw [succ_eq cyc i hi]]
    exact h
  have heights (i : Nat) : 0<dot3 n (sub3 (V i) O) := hh (i%cyc.length) (Nat.mod_lt _ (by omega))
  have sides : PolygonOrdering.SameSide P cyc.length := by
    intro i hi j t hj ht hj1 hj2 ht1 ht2
    have hj' := side i j (by omega) (by simpa only [Nat.mod_eq_of_lt hj] using hj1)
      (by simpa only [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hi] using hj2)
    have ht' := side i t (by omega) (by simpa only [Nat.mod_eq_of_lt ht] using ht1)
      (by simpa only [Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hi] using ht2)
    apply SectionPolygon.supported_edge n O (V i) (V (i+1)) (V j) (V t) hn (heights _) (heights _) (heights _) (heights _)
    have e := Rat.mul_pos hj' ht'
    rcases hs with rfl|rfl <;> grind
  refine ⟨fun i hi => ?_,?_⟩
  · have ne := modulo_distinct cyc.length i hk hi
    have h := side i (i+2) hi ne.1 ne.2
    intro e
    change FanCone.signedVolume ⟨O,V i,V (i+1)⟩ (V (i+2))=0 at e
    rw [e] at h; grind
  · have hstart := sides 0 (by omega) 2 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases h : 0<TriangleSemantics.orient (P 0) (P 1) (P 2)
    · exact ⟨false,PolygonOrdering.increasing_triples P _ (PolygonOrdering.left_of_support P _ (by omega) sides h)⟩
    · let Q := fun i => SectionPolygon.chart true n O (V i)
      have ei (i j t : Nat) : TriangleSemantics.orient (Q i) (Q j) (Q t)= -TriangleSemantics.orient (P i) (P j) (P t) :=
        SectionPolygon.chart_orientation _ _ _ _ _
      have nz : TriangleSemantics.orient (P 0) (P 1) (P 2)≠0 := by
        intro z
        change 0<TriangleSemantics.orient (P 0) (P 1) (P 2)*TriangleSemantics.orient (P 0) (P 1) (P 2) at hstart
        rw [z] at hstart
        rw [Rat.zero_mul] at hstart
        exact Rat.lt_irrefl hstart
      have g : 0<TriangleSemantics.orient (Q 0) (Q 1) (Q 2) := by
        rw [ei]
        exact flip_positive _ h nz
      have t : PolygonOrdering.SameSide Q cyc.length := by
        intro i hi j t hj ht hj1 hj2 ht1 ht2
        rw [ei,ei]; have := sides i hi j t hj ht hj1 hj2 ht1 ht2; grind
      exact ⟨true,PolygonOrdering.increasing_triples Q _ (PolygonOrdering.left_of_support Q _ (by omega) t g)⟩

end ConvexUnfolding.SectionJ.LinkSection

#print axioms ConvexUnfolding.SectionJ.LinkSection.ring_orientation
