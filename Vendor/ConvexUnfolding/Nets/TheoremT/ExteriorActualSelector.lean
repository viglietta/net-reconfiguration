module

public import ConvexUnfolding.Nets.TheoremT.ExteriorPortFields

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The exterior selector evaluated at actual source sums and moments

The field on the complete decoded exterior is pulled into the single source
frame, then normalized by subtracting the rigid extension at port 2.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionI.Fib.MC
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

noncomputable section

theorem source_phases_layout (P : Nat → Q2) (N : Nat) (e : W)
    (s0 s : Rat) (m0 m : Q2) :
    sourcePhases (lP P N (layoutOf P N e)) s0 s m0.1 m0.2 m.1 m.2=
      sourcePhases P s0 s m0.1 m0.2 m.1 m.2 := by
  have hr : ∀ i, i<3 → lP P N (layoutOf P N e) i=P i := by
    intro i hi
    unfold lP lpt
    rw [ite_eq_left (by omega)]
  simp only [sourcePhases,bary,hr 0 (by decide),hr 1 (by decide),hr 2 (by decide)]

theorem selected_motion (P : Nat → Q2) (N : Nat) (e : W) (Z : Nat → Fin 3 → Q2)
    (hg : SelectedCornerGlued P N e Z) (ω : Rat) (b : Q2) :
    SelectedCornerGlued P N e (subtractMotion (nominalLayout P N e) Z ω b) := by
  intro h hm a c hl he
  apply subtractMotion_glue_at
  · rw [nominalLayout_corner,nominalLayout_corner,hl]
  · exact hg h hm a c hl he

def inPortTwoFrame (P : Nat → Q2) (N : Nat) (e : W)
    (u : Nat → Nat → Q2) (Z : Nat → Fin 3 → Q2) : Nat → Fin 3 → Q2 :=
  subtractMotion (nominalLayout P N e) Z (Hol.rotOf P u 0 0 2)
    (sub (u 0 0) (smul (Hol.rotOf P u 0 0 2) (J (P 0))))

theorem normalized_corner (P : Nat → Q2) (N : Nat) (e : W)
    (u : Nat → Nat → Q2) (Z : Nat → Fin 3 → Q2) (f : Nat) (k : Fin 3) :
    inPortTwoFrame P N e u Z f k=
      sub2 (Z f k) (Capped.port N P u 2 (corner (nominalLayout P N e f) k)) := by
  rw [source_port_two_motion]
  rfl

/-- This uses the unaltered actual curvatures for the selected and total
masses and first moments. All extant hypotheses concern the reference output,
actual field, valid route, cut forest, or exterior decoder. -/
theorem actual_selector (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (mask : W)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (q : Nat → Triangle Rat)
    (hq : ConvexUnfolding.SectionJ.Fib.RefTreeGeometry
      (Labels.recordInput x mask) (Labels.recordPoint x o mask) q)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FirstOrderField (Labels.recordInput x mask).length
      (DeterministicTreeChecker.parent (Labels.recordInput x mask))
      (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) q (Labels.recordHeight x o mask) U)
    (hpatch : PatchTree (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (own : List Nat)
    (hcut : ThreeRootCut (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (hown : IsOwnerWord (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask) own)
    (hno2 : ∀ z, Capped.src (srcN x) z → ownM own z≠2)
    (e : W) (he : extPart 2697 (extPos (srcN x)) mask=e) (hd : decode (srcN x) e=true) :
    ∃ ordS ordE : Nat → Order,
      (∀ f, f≤2*srcN x → ∀ k : Fin 3,
        Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ordS f).index k)=
          SourceFlat.label (srcN x) f k) ∧ ExteriorOrderLabels x mask ordE ∧
      let N := srcN x
      let P := refP o
      let s := SourceFlat.face N P 0
      let t := permute (ordS 0) (q (Labels.faceInTree x mask 0))
      let u := sourceU N (sourceFrameField s t x mask ordS U)
      let κ := Capped.curv N P u
      let A := Capped.selected N own 0
      let B := Capped.sources N
      let Z := exteriorFrameField s t x mask ordE U
      FieldStrain (2*N+1) (SourceFlat.face N P)
        (fun f k => refH o (SourceFlat.label N f k)) 0 (sourceFrameField s t x mask ordS U) ∧
      ∀ f, f<1797 → ∀ k : Fin 3,
        sourceValue P (refH o) N e (Capped.mass A κ) (Capped.mass B κ)
          (Capped.moment A P κ) (Capped.moment B P κ) f k.val=inPortTwoFrame P N e u Z f k := by
  obtain ⟨ordS,hS,hVs,hph⟩ := actual_source_ports x src hx mask hr o href q hq U hU
    hpatch own hcut hown hno2
  obtain ⟨ordE,hE⟩ := exterior_record_orders x src hx mask hr
  refine ⟨ordS,ordE,hS,hE,?_⟩
  let N := srcN x
  let P := refP o
  let H := refH o
  let s := SourceFlat.face N P 0
  let t := permute (ordS 0) (q (Labels.faceInTree x mask 0))
  let V := sourceFrameField s t x mask ordS U
  let u := sourceU N V
  let κ := Capped.curv N P u
  let A := Capped.selected N own 0
  let B := Capped.sources N
  let Z := exteriorFrameField s t x mask ordE U
  let Wf := inPortTwoFrame P N e u Z
  let s0 := Capped.mass A κ
  let st := Capped.mass B κ
  let m0 := Capped.moment A P κ
  let mt := Capped.moment B P κ
  have hN := Val.srcN_pos x src hx
  obtain ⟨hz,hg⟩ := actual_exterior_field x src hx mask hr o href q hq U hU hpatch ordS ordE hS hE e he hd
  have hstrain : FieldStrain 1797 (nominalLayout P N e) (nominalHeight P H N e) 0 Wf :=
    subtractMotion_strain _ _ _ _ Z _ _ hz
  have hglue : SelectedCornerGlued P N e Wf := selected_motion P N e Z hg _ _
  have hp : ModelPortValues P H N e Wf
      (sourcePhases (lP P N (layoutOf P N e)) s0 st m0.1 m0.2 mt.1 mt.2) := by
    rw [source_phases_layout P N e s0 st m0 mt]
    intro i hi
    have hglt : bridgeFace i<1797 := Nat.lt_trans (port_faces_upper i hi) (by decide)
    obtain ⟨_,_,hfirst,hlast⟩ := cyclic_port_labels N hN i hi
    have hj : successor i<3 := Nat.mod_lt _ (by decide)
    have hc : ∀ k : Fin 3, corner (nominalLayout P N e (bridgeFace i)) k=
        P (Labels.labelAt (portLabels i) k) := by
      intro k
      rw [upper_nominal_corner P N e (bridgeFace i) (port_faces_upper i hi) k,port_exterior_labels N i hi]
    have hh : ∀ k : Fin 3, nominalHeight P H N e (bridgeFace i) k=
        H (Labels.labelAt (portLabels i) k) := by
      intro k
      change tableHeight P H N e (bridgeFace i) k=_
      rw [table_height_original P H N e _ hglt k,port_exterior_labels N i hi]
    obtain ⟨hza,hzb⟩ := retained_field x src hx mask hr U hU.1 ordS ordE hS hE e he hd s t i hi
    obtain ⟨hva,hvb⟩ := source_rigid_endpoints x src hx o href V hVs i hi
    have ez0 : Z (bridgeFace i) 0=Capped.port N P u i (P i) := hza.symm.trans hva.symm
    have ez2 : Z (bridgeFace i) 2=Capped.port N P u i (P (successor i)) := hzb.symm.trans hvb.symm
    refine ⟨0,2,by decide,?_,?_,?_,?_⟩
    · rw [hc 0,hfirst]
      unfold lP lpt
      rw [ite_eq_left (by omega)]
    · rw [hh 0,hh 2,hfirst,hlast]
      exact (reference_root_heights coeffHeight x src hx o href i hi).trans
        (reference_root_heights coeffHeight x src hx o href _ hj).symm
    · change inPortTwoFrame P N e u Z (bridgeFace i) 0=_
      rw [normalized_corner,hc 0,hfirst,ez0]
      exact hph i hi (P i)
    · change inPortTwoFrame P N e u Z (bridgeFace i) 2=_
      rw [normalized_corner,hc 2,hlast,ez2]
      exact hph i hi (P (successor i))
  refine ⟨hVs,?_⟩
  intro f hf k
  exact sourceValue_eq_corners_of_ports P H N e (actual_footprint coeffHeight x src hx o href)
    hd Wf hstrain hglue s0 st m0 mt hp f hf k (decoded_selector_coverage P H N hN e hd f hf)

#print axioms actual_selector
end
end ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
