module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPlacement
public import ConvexUnfolding.Nets.Unfoldings.SourcePorts
public import ConvexUnfolding.Nets.Unfoldings.FieldMotion

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The checker field on the three retained source-to-exterior ports

Both local corner orders use the cyclic edge from root `i` to its successor.
The sorted record-edge order reverses the last port, and the rigid extensions
in the source holonomy reverse the last two ports.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.CT
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.SourcePatchLabels
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

noncomputable section

def successor (i : Nat) := (i+1)%3

theorem cyclic_port_labels (N : Nat) (hN : 0<N) (i : Nat) (hi : i<3) :
    SourceFlat.label N (portFace N i) 0=i ∧
    SourceFlat.label N (portFace N i) 1=successor i ∧
    Labels.labelAt (portLabels i) 0=i ∧ Labels.labelAt (portLabels i) 2=successor i := by
  have g0 : gen 2 285 N 0=(2,0,285) := by
    simpa [SourceFlat.prevLabel] using SourceFlat.gen_left N 0 hN
  have g1 : gen 2 285 N 1=(1,2,285) := by
    simpa [SourceFlat.prevLabel] using SourceFlat.gen_right N 0 hN
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    simp [SourceFlat.label,portFace,SourceFlat.gen_base N hN,g0,g1,
      Labels.labelAt,portLabels,successor]

/-- The retained edge identifies source corners 0,1 with exterior corners 0,2
in the same pulled-back field, including the port whose sorted order reverses. -/
theorem retained_field (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldGlued (trF (Labels.mesh x) mask)
      (DeterministicTreeChecker.parent (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.left (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.right (trIn (Labels.mesh x) mask)) U)
    (ordS ordE : Nat → Order)
    (hS : ∀ f, f≤2*srcN x → ∀ k : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ordS f).index k)=
        SourceFlat.label (srcN x) f k)
    (hE : ExteriorOrderLabels x mask ordE)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (hd : decode (srcN x) e=true)
    (s t : Triangle Rat) (i : Nat) (hi : i<3) :
    let V := sourceFrameField s t x mask ordS U
    let Z := exteriorFrameField s t x mask ordE U
    V (portFace (srcN x) i) 0=Z (bridgeFace i) 0 ∧
      V (portFace (srcN x) i) 1=Z (bridgeFace i) 2 := by
  have hN := Val.srcN_pos x src hx
  have hf := (source_port_labels (srcN x) hN i hi).1
  have hg : bridgeFace i<1797 := Nat.lt_trans (port_faces_upper i hi) (by decide)
  obtain ⟨ha,hb,hc,hd'⟩ := cyclic_port_labels (srcN x) hN i hi
  have hls : ∀ k : Fin 3, RT.labT (Labels.labelOfData (Labels.data x)) (Labels.mesh x) mask
      (Labels.faceInTree x mask (portFace (srcN x) i)) ((ordS (portFace (srcN x) i)).index k)=
      SourceFlat.label (srcN x) (portFace (srcN x) i) k := by
    intro k
    rw [Labels.labT_eq_recordLabel x src hx mask hr _
      (full_face_tree_lt x src hx mask hr _ (by unfold nFaces; omega))]
    exact hS _ hf k
  have hle : ∀ k : Fin 3, RT.labT (Labels.labelOfData (Labels.data x)) (Labels.mesh x) mask
      (exteriorTreeFace x mask (bridgeFace i)) ((ordE (bridgeFace i)).index k)=
      Labels.labelAt (portLabels i) k := by
    intro k
    rw [exterior_labT x src hx mask hr ordE hE _ hg k,port_exterior_labels _ i hi]
  obtain ⟨hp,heq,hfaces⟩ := port_record_edge x src hx mask i hi
  have hkeep := actual_port_bit _ hN mask e he hd i hi
  have hs0 := (hls 0).trans ha
  have hs1 := (hls 1).trans hb
  have he0 := (hle 0).trans hc
  have he2 := (hle 2).trans hd'
  have align := retained_route_label_glue (Labels.mesh x) mask (Labels.mesh_valid x src hx) hr
    (Labels.labelOfData (Labels.data x)) U hU (actual_record_labels_injective x src hx mask hr)
    _ hp hkeep _ _ hfaces
  by_cases hlast : i=2
  · have hsort : portEdge i=(successor i,i) := by subst i; rfl
    rw [hsort] at heq
    have h := align _ _ _ _ (hs1.trans (congrArg Prod.fst heq).symm)
      (hs0.trans (congrArg Prod.snd heq).symm) (he2.trans (congrArg Prod.fst heq).symm)
      (he0.trans (congrArg Prod.snd heq).symm)
    exact ⟨congrArg (pullVector s t) h.2,congrArg (pullVector s t) h.1⟩
  · have hsort : portEdge i=(i,successor i) := by
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl
    rw [hsort] at heq
    have h := align _ _ _ _ (hs0.trans (congrArg Prod.fst heq).symm)
      (hs1.trans (congrArg Prod.snd heq).symm) (he0.trans (congrArg Prod.fst heq).symm)
      (he2.trans (congrArg Prod.snd heq).symm)
    exact ⟨congrArg (pullVector s t) h.1,congrArg (pullVector s t) h.2⟩

theorem rigid_endpoints (P : Nat → Q2) (u : Nat → Nat → Q2) (f z w : Nat)
    (hn : sq (sub (P w) (P z))≠0)
    (hp : dot (sub (P w) (P z)) (sub (u f w) (u f z))=0) :
    Capped.edgeRigid P u f z w (P z)=u f z ∧ Capped.edgeRigid P u f z w (P w)=u f w := by
  have h := perp_eq (sub (P w) (P z)) (sub (u f w) (u f z)) hn hp
  change sub (u f w) (u f z)=smul (Hol.rotOf P u f z w) (J (sub (P w) (P z))) at h
  constructor
  · apply Prod.ext <;> simp [Capped.edgeRigid,sub,smul,J,add] <;> grind
  · unfold Capped.edgeRigid
    rw [← h]
    apply Prod.ext <;> simp [sub,add] <;> grind

theorem source_rigid_endpoints (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (href : Con.reference coeffHeight x=some o) (V : Nat → Fin 3 → Point Rat)
    (hs : FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (refP o))
      (fun f k => refH o (SourceFlat.label (srcN x) f k)) 0 V)
    (i : Nat) (hi : i<3) :
    let u := sourceU (srcN x) V
    Capped.port (srcN x) (refP o) u i (refP o i)=V (portFace (srcN x) i) 0 ∧
    Capped.port (srcN x) (refP o) u i (refP o (successor i))=V (portFace (srcN x) i) 1 := by
  let N := srcN x
  let P := refP o
  let f := portFace N i
  let u := sourceU N V
  let j := successor i
  have hN := Val.srcN_pos x src hx
  have hj : j<3 := Nat.mod_lt _ (by decide)
  have hf : f≤2*N := (source_port_labels N hN i hi).1
  obtain ⟨ha,hb,_,_⟩ := cyclic_port_labels N hN i hi
  have hua : u f i=V f 0 := (congrArg (u f) ha.symm).trans (sourceU_corner N hN V f hf 0)
  have hub : u f j=V f 1 := (congrArg (u f) hb.symm).trans (sourceU_corner N hN V f hf 1)
  have hn : sq (sub (P j) (P i))≠0 := by
    obtain ⟨h0,h1,h2⟩ := SourceFlat.reference_roots coeffHeight x src hx o href
    change sq (sub (refP o (successor i)) (refP o i))≠0
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    all_goals simp only [show successor 0=1 from rfl,show successor 1=2 from rfl,
      show successor 2=0 from rfl,h0,h1,h2]
    all_goals decide +kernel
  have hp : dot (sub (P j) (P i)) (sub (u f j) (u f i))=0 := by
    have hh := hs f (by omega) 0 1
    dsimp only at hh
    rw [SourceFlat.corner_face,SourceFlat.corner_face,ha,hb,
      reference_root_heights coeffHeight x src hx o href i hi,
      reference_root_heights coeffHeight x src hx o href _ hj] at hh
    rw [hua,hub]
    change dot (sub (refP o (successor i)) (refP o i)) (sub (V f 1) (V f 0))=0
    grind
  have hport : ∀ p, Capped.port N P u i p=Capped.edgeRigid P u f i j p := by
    have hrev := Capped.edgeRigid_reverse P u f i j hn hp
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · intro p; rfl
    · exact hrev
    · exact hrev
  obtain ⟨hz,hw⟩ := rigid_endpoints P u f i j hn hp
  exact ⟨(hport (P i)).trans (hz.trans hua),(hport (P j)).trans (hw.trans hub)⟩

#print axioms retained_field
#print axioms source_rigid_endpoints
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
