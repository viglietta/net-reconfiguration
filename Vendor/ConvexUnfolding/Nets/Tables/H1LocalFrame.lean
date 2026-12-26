module

public import ConvexUnfolding.Nets.Tables.H1GuardField
public import ConvexUnfolding.Nets.Tables.H1FieldCurvature
public import ConvexUnfolding.Nets.Tables.H1EdgeSide
public import ConvexUnfolding.Nets.Tables.H1LocalCutWitness

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

Exact identification of the template vertex/face indices with the guard's
reference traversal and with its transported physical first-order field.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionC ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.H1Cert ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def h1MeshOrder (j : Nat) : Order := if (guardSpec j).negative then .acb else .abc

theorem h1_face_block (N j q : Nat) (hj : j<13) (hq : q<templateFaces.length) :
    externalFace N (guardOff j+q) = HistoryPlan.mapLabels (sh N) (guardImg (guardSpec j) (h1FaceAt q)) := by
  have h137 : q<137 := hq
  have he := congrArg (fun fs : List (Nat × Nat × Nat) => fs[q]?) (guardFaces_eq N j hj)
  simp only [guardFaces,List.getElem?_take_of_lt h137,List.getElem?_drop,List.getElem?_map,
    List.getElem?_eq_getElem hq,Option.map_some] at he
  rw [externalFace,List.getD_eq_getElem?_getD,he]
  simp only [Option.getD_some,h1FaceAt,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hq,Option.getD_some]

theorem h1_mesh_corner (N j q : Nat) (hj : j<13) (hq : q<templateFaces.length) (k : Fin 3) :
    Labels.labelAt (externalFace N (guardOff j+q)) ((h1MeshOrder j).index k) =
      guardLabel N j (HGT.corner (h1FaceAt q) k.val) := by
  rw [h1_face_block N j q hj hq]
  rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> cases hs : (guardSpec j).negative <;>
    simp only [h1MeshOrder,guardImg,hs,Bool.false_eq_true,ite_false,ite_true] <;> rfl

theorem h1_local_guard_face (j q : Nat) (hj : j<13) (hq : q<templateFaces.length) :
    guardOff j+q∈localGuard j := by
  have hguard := (guard_slices_checked ⟨j,hj⟩).1
  change localGuard j=List.range' (guardOff j) 137 at hguard
  rw [hguard,List.mem_range'_1]
  have hb : q<137 := hq
  omega

set_option maxRecDepth 8192 in
theorem h1_distinct_checked : templateFaces.all (fun f => decide (f.1≠f.2.1 ∧ f.2.1≠f.2.2 ∧ f.1≠f.2.2))=true :=
  by decide +kernel

def h1GuardUField (j : Nat) (V : Nat → Fin 3 → Q2) : Nat → Nat → Q2 :=
  Fib.CT.uOf (fun q k => HGT.corner (h1FaceAt q) k.val)
    (fun q k => V (guardOff j+q) ((h1MeshOrder j).index k))

theorem h1_local_corner_value (j q : Nat) (hq : q<templateFaces.length) (V : Nat → Fin 3 → Q2) (k : Fin 3) :
    h1GuardUField j V q (HGT.corner (h1FaceAt q) k.val)=V (guardOff j+q) ((h1MeshOrder j).index k) := by
  apply Fib.CT.uOf_corner
  have mem : h1FaceAt q∈templateFaces := by
    rw [h1FaceAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hq,Option.getD_some]
    exact List.getElem_mem hq
  exact of_decide_eq_true (List.all_eq_true.mp h1_distinct_checked _ mem)

noncomputable section
theorem h1_actual_local_geometry (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (ho : Con.reference coeffHeight x=some o)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldStrain (Labels.recordInput x mask).length q (Labels.recordHeight x o mask) 0 U)
    (j : Nat) (hj : j<13) (hc : GuardConnected (srcN x) mask j) :
    let N := srcN x
    let P := h1RawTriangle (refP o) N
    let Q := fun f => permute (ord f) (q (exteriorTreeFace x mask f))
    let V := exteriorFrameField (P (guardOff j)) (Q (guardOff j)) x mask ord U
    let H := fun w => refH o (guardLabel N j w)
    let pos := fun w => refP o (guardLabel N j w)
    let u := h1GuardUField j V
    (∀ f, f<templateFaces.length → Nondegenerate (h1FaceTriangle pos f)) ∧
      ∀ f, f<templateFaces.length → ∀ a b : Fin 3,
        let z := HGT.corner (h1FaceAt f) a.val
        let w := HGT.corner (h1FaceAt f) b.val
        2*dot (sub (pos w) (pos z)) (sub (u f w) (u f z))=(H w-H z)*(H w-H z) := by
  intro N P Q V H pos u
  have hP := actual_footprint coeffHeight x src hx o ho
  have him (w : Nat) (hw : w<71) : pos w=h1Image (h1GuardOrigin j) (h1GuardU j) (h1GuardV j) (h1TemplatePoint w) :=
    (hP _ (h1_guard_vertex_lt j w hj hw)).trans (h1_footprint_image j w hj hw)
  constructor
  · intro f hf
    have hmem : h1FaceAt f∈templateFaces := by
      rw [h1FaceAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hf,Option.getD_some]
      exact List.getElem_mem hf
    have hlow := h1_reference_area_floor pos j hj him _ hmem
    have hpos : 0<1/SectionC.DyadicBounds.power 338 := SectionC.DyadicBounds.radius_pos 338
    change det2 (sub2 (pos (h1FaceAt f).2.1) (pos (h1FaceAt f).1))
      (sub2 (pos (h1FaceAt f).2.2) (pos (h1FaceAt f).1))≠0
    intro h
    rw [h,Rat.abs_zero] at hlow
    grind only
  · intro f hf a b
    have hs := h1_guard_field_strain x src hx o ho mask hr q hq ord hord U hU j hj hc
      _ (h1_local_guard_face j f hj hf) ((h1MeshOrder j).index a) ((h1MeshOrder j).index b)
    simpa only [h1_raw_corner,h1_mesh_corner (srcN x) j f hj hf,h1_local_corner_value j f hf,u,V,H,pos,N,P,Q,
      h1_local_corner_value] using hs

theorem h1_actual_field_kappa (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (ho : Con.reference coeffHeight x=some o)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (q : Nat → Triangle Rat)
    (hq : Fib.RefTreeGeometry (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldStrain (Labels.recordInput x mask).length q (Labels.recordHeight x o mask) 0 U)
    (j : Nat) (hj : j<13) (hc : GuardConnected (srcN x) mask j) (z : Nat) (hz : IsHelper z) :
    let N := srcN x
    let P := h1RawTriangle (refP o) N
    let Q := fun f => permute (ord f) (q (exteriorTreeFace x mask f))
    let V := exteriorFrameField (P (guardOff j)) (Q (guardOff j)) x mask ord U
    let H := fun w => refH o (guardLabel N j w)
    let pos := fun w => refP o (guardLabel N j w)
    Fib.Hol.kap pos (h1GuardUField j V) h1LeftFace z (h1Neighbours z) = starCurv pos (h1Star z) H := by
  intro N P Q V H pos
  obtain ⟨hn,hs⟩ := h1_actual_local_geometry x src hx o ho mask hr q hq ord hord U hU j hj hc
  exact h1_field_curvature pos H (h1GuardUField j V) hn hs z hz
end
end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_actual_field_kappa
