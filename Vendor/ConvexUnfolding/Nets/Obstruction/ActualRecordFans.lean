module

public import ConvexUnfolding.Nets.Obstruction.MeshInterval
public import ConvexUnfolding.Nets.Obstruction.FanGlue
public import ConvexUnfolding.Nets.Obstruction.PhysicalLinks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Weak and strong geometry of the inherited arbitrary-length record fan
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.ActualRecordFans

open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.BinaryTarget ConvexUnfolding.RationalArea
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Val (LinkCycle)
open FacePositions (label)

private theorem in_chain (m : Mesh) (M : List Bool) (l : List Nat) (h : FwdB2.FanChainT m M l)
    (i : Nat) (hi : i+1<l.length) : FwdB2.JoinedT m M (l.getD i 0) (l.getD (i+1) 0) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases l with
    | nil => simp at hi
    | cons b t =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem physical (data : Data) (m : Mesh) (hm : meshFromData data=some m)
    (links : ∀a, a<(points data).length → ∃l, LinkCycle (faceLabels data) a l)
    (M : List Bool) (hr : RouteValid m M (traversal m M)) (i j : Nat) (hij : i≠j)
    (hfan : FwdB2.FanT m M i j) (hn : ¬PairClasses.Hinge m M (FwdB2.mfOf m M i) (FwdB2.mfOf m M j))
    (q : Nat → Triangle Rat) (hgl : MaskGlued m M q)
    (hdev : ∀f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hdis : ∀f g, PairClasses.Hinge m M f g → InteriorsDisjoint (q f) (q g)) :
    let f := FwdB2.mfOf m M i
    let g := FwdB2.mfOf m M j
    InteriorsDisjoint (q f) (q g) ∧ ClosedContact.ContactGlued (q f) (q g) (fun z => MeshGlue.meshGlueB m M f g z.val) := by
  classical
  obtain ⟨l,v,hh,hl,hd,chain,corners⟩ := hfan
  let r := traversal m M
  let F := fun t => FwdB2.mfOf m M (l.getD t 0)
  have hlpos : 0<l.length := by cases l <;> simp_all
  have hfirst : l.getD 0 0=i := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hlpos] at hh
    rw [←List.getElem_eq_getD (h:=hlpos)]; exact Option.some.inj hh
  have hlast : l.getD (l.length-1) 0=j := by
    have hlt : l.length-1<l.length := by omega
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem hlt] at hl
    rw [←List.getElem_eq_getD (h:=hlt)]; exact Option.some.inj hl
  have facts (t : Nat) (ht : t<l.length) :=
    corners (l.getD t 0) (SectionI.Val.getD_mem_of_lt l t ht)
  have inroute (t : Nat) (ht : t<l.length) : l.getD t 0<r.length := by
    have h := (facts t ht).1; simpa [r,CT.trF,CT.trIn] using h
  have bound (t : Nat) (ht : t<l.length) : F t<m.faces.length := (hr.2.2.2.2.2.2.1 _ (inroute t ht)).1
  have simple (u w : Nat) (huw : u<w) (hw : w<l.length) : F u≠F w := by
    intro e
    have he := route_source_injective m M r hr _ _ (inroute u (by omega)) (inroute w hw) e
    exact SectionI.Val.getD_ne_of_ne l hd u w (by omega) hw (by omega) he
  have joints (t : Nat) (ht : t+1<l.length) : PairClasses.Hinge m M (F t) (F (t+1)) := by
    rcases in_chain m M l chain t ht with ⟨hz,hp⟩|⟨hz,hp⟩
    · exact FanGlue.mesh_hinge_of_parent m M hr _ _ (facts (t+1) ht).1 hz hp
    · obtain ⟨k,hk,hbit,e⟩ := FanGlue.mesh_hinge_of_parent m M hr _ _ (facts t (by omega)).1 hz hp
      exact ⟨k,hk,hbit,Or.comm.mp e⟩
  have len : 3≤l.length := by
    apply Classical.byContradiction
    intro z
    by_cases e : l.length=1
    · rw [e] at hlast; exact hij (hfirst.symm.trans hlast)
    · have k2 : l.length=2 := by omega
      have he := joints 0 (by omega)
      change PairClasses.Hinge m M (FwdB2.mfOf m M (l.getD 0 0)) (FwdB2.mfOf m M (l.getD 1 0)) at he
      rw [k2] at hlast
      rw [hfirst,hlast] at he
      exact hn he
  have c (t : Nat) (ht : t<l.length) : ∃u, spatialCorner (faceAt m (F t)).triangle u=v := by
    obtain ⟨_,hp⟩ := facts t ht
    have e : ∃u, spatialCorner (DeterministicTreeChecker.face (records m r) (l.getD t 0)) u=v := by
      rcases hp with z|z|z
      · exact ⟨0,z.symm⟩
      · exact ⟨1,z.symm⟩
      · exact ⟨2,z.symm⟩
    obtain ⟨u,eu⟩ := e
    rw [face_record m r _ (inroute t ht),spatialCorner_spatial] at eu
    exact ⟨_,eu⟩
  obtain ⟨u0,eu⟩ := c 0 hlpos
  let a := BodyFacets.labAt (label data (F 0)) u0
  have anchor (t : Nat) (ht : t<l.length) : ∃u, BodyFacets.labAt (label data (F t)) u=a := by
    obtain ⟨u,eq⟩ := c t ht
    exact ⟨u,BodyFacets.label_of_corner data m hm _ _ (bound t ht) (bound 0 hlpos) u u0 (eq.trans eu.symm)⟩
  obtain ⟨cyc,hc⟩ := links a (BodyFacets.labAt_lt data m hm _ (bound 0 hlpos) u0)
  have real := MeshInterval.contacts data m hm a cyc hc M F l.length len bound simple anchor joints q hgl hdev
    (fun t ht => hdis _ _ (joints t ht))
  simpa only [F,hfirst,hlast] using real

end ConvexUnfolding.SectionJ.ActualRecordFans

#print axioms ConvexUnfolding.SectionJ.ActualRecordFans.physical
