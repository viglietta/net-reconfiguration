module

public import ConvexUnfolding.Nets.Obstruction.LinkSection
public import ConvexUnfolding.Nets.Obstruction.SectionRing
public import ConvexUnfolding.Nets.Obstruction.IntrinsicFanContact

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Intrinsic angle defect and strong contact for actual target link intervals

All physical heights, projected polygon orientations and strict dihedral
tests come from the original target validator and labelled cyclic link.
Unused sectors can be developed independently, so a retained interval need
only provide its own actual developed faces.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.ActualLinkDefect

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.RationalArea ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI.Val (LinkCycle sort3 nxt cycle_face)
open ConvexUnfolding.SectionI.Strong
open LinkSection (index)

def tri (data : Data) (a : Nat) (cyc : List Nat) (i : Nat) : SpatialTriangle :=
  ⟨pointAt (points data) a,pointAt (points data) (index cyc i),pointAt (points data) (index cyc (i+1))⟩

private theorem facet_mem (data : Data) (a : Nat) (cyc : List Nat) (hc : LinkCycle (faceLabels data) a cyc)
    (i : Nat) (hi : i<cyc.length) : sort3 a (index cyc i) (index cyc (i+1)) ∈ faceLabels data := by
  have e := hc.2.2.2 i hi
  rw [LinkSection.index_eq cyc hi]
  change sort3 a _ (cyc.getD ((i+1)%cyc.length) 0) ∈ _
  rw [LinkSection.succ_eq _ _ hi]; exact e

theorem ring_bound (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (a : Nat) (cyc : List Nat) (hc : LinkCycle (faceLabels data) a cyc) (q : Nat → Triangle Rat)
    (hdev : ∀i, i<cyc.length → Develops (q i) (tri data a cyc i) ∧ 0<orient (q i).a (q i).b (q i).c) :
    AngleAddition.Before (PolygonBudget.total (fun i => PolygonAngles.angle (q i).a (q i).b (q i).c) cyc.length)
      (AngleComparison.halves 2) := by
  have hk := hc.1
  let O := pointAt (points data) a
  let V := fun i => pointAt (points data) (index cyc i)
  have ok := LinkSection.faceOK data m hm
  obtain ⟨f,hf,p,eqf⟩ := LinkFacets.ordered_face data m hm _ _ _ (facet_mem data a cyc hc 0 (by omega))
  have eO := congrArg SpatialTriangle.a eqf
  change spatialCorner (faceAt m f).triangle p.first=O at eO
  obtain ⟨n,hn,heights⟩ := CrossSection.target_section data m hm f hf p.first
  rw [eO] at heights
  have height (i : Nat) (hi : i<cyc.length) :
      0<dot3 n (sub3 (pointAt (points data) (cyc.getD i 0)) O) := by
    have cf := cycle_face ok hc i hi
    have he := cf.2.2.2.2.1
    have nei : pointAt (points data) (cyc.getD i 0)≠O :=
      fun h => he.symm (HullEdgeIncidence.pointAt_index_injective _ (BodyFacets.points_nodup data m hm) _ _ cf.2.2.1 cf.2.1 h)
    exact (heights _ (pointAt_mem _ _ cf.2.2.1) nei).1
  obtain ⟨hv,swap,hp⟩ := LinkSection.ring_orientation (points data) (faceLabels data) a cyc ok hc n hn height
  let k := cyc.length-3
  have len : k+3=cyc.length := by unfold k; omega
  have wrap : V (k+3)=V 0 := by simp [V,index,len]
  have wrap' : V (k+4)=V 1 := by
    have e : k+4=cyc.length+1 := by omega
    simp only [V,index,e,Nat.add_mod_left]
  have ans := SectionRing.strict_defect swap n O V q k hn wrap wrap' (fun i hi => by
    have h := height i (by omega)
    simpa only [V,LinkSection.index_eq cyc (show i<cyc.length by omega)] using h)
    (fun i hi => hv i (by omega)) (fun i hi => (hdev i (by omega)).1) (fun i hi => (hdev i (by omega)).2)
    (fun i j t hij hjt ht => hp i j t hij hjt (by omega))
  rwa [len] at ans

/-- Apex-only closed contact for any developed initial interval of a genuine
cyclic vertex link in the accepted binary target. -/
theorem interval_contact (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (a : Nat) (cyc : List Nat) (hc : LinkCycle (faceLabels data) a cyc)
    (o : Point Rat) (A : Nat → Point Rat) (k : Nat) (hk : k≤cyc.length)
    (hdev : ∀i, i<k → Develops (⟨o,A i,A (i+1)⟩ : Triangle Rat) (tri data a cyc i) ∧ 0<orient o (A i) (A (i+1)))
    (i j : Nat) (hi : 1≤i) (hij : i+2≤j) (hj : j≤k) (g : Fin 3 → Bool) (hg : g 0=true) :
    ClosedContact.ContactGlued (⟨o,A (i-1),A i⟩ : Triangle Rat) ⟨o,A (j-1),A j⟩ g := by
  classical
  have fill (v : Nat) (hv : v<cyc.length) : ∃z : Triangle Rat, Develops z (tri data a cyc v) ∧ 0<orient z.a z.b z.c :=
    LinkFacets.actual_development data m hm a _ _ (facet_mem data a cyc hc v hv)
  let q := fun v => if v<k then (⟨o,A v,A (v+1)⟩ : Triangle Rat)
    else if h : v<cyc.length then Classical.choose (fill v h) else ⟨o,o,o⟩
  have qq (v : Nat) (hv : v<cyc.length) : Develops (q v) (tri data a cyc v) ∧ 0<orient (q v).a (q v).b (q v).c := by
    by_cases h : v<k
    · simpa only [q,ite_eq_left h] using hdev v h
    · simpa only [q,ite_eq_right h,dite_eq_left hv] using Classical.choose_spec (fill v hv)
  have bd := IntrinsicFanContact.prefix_bound _ hk (ring_bound data m hm a cyc hc q qq)
  have eqv (n : Nat) (hn : n≤k) : PolygonBudget.total (fun v => PolygonAngles.angle (q v).a (q v).b (q v).c) n =
      PolygonBudget.total (fun v => PolygonAngles.angle o (A v) (A (v+1))) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [PolygonBudget.total,ih (by omega),q,ite_eq_left (show n<k by omega)]
  rw [eqv k (by omega)] at bd
  exact IntrinsicFanContact.contact o A k (fun v hv => (hdev v hv).2) bd i j hi hij hj g hg

end ConvexUnfolding.SectionJ.ActualLinkDefect

#print axioms ConvexUnfolding.SectionJ.ActualLinkDefect.interval_contact
