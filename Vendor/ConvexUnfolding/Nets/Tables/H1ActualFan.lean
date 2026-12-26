module

public import ConvexUnfolding.Nets.Tables.H1LocalFrame

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The archived stars have the common strain at every spoke and common endpoint
velocities on the spokes kept by the actual mask. These are precisely the
gluing and compatibility needed for the subtree and sector identities.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionC ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.H1Cert ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.Saturation ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionI.Fib.CT (trF trIn)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

theorem h1_local_spoke_compat (p : Nat → Q2) (H : Nat → Rat) (u : Nat → Nat → Q2)
    (hn : ∀ q, q<templateFaces.length → Nondegenerate (h1FaceTriangle p q))
    (hs : ∀ q, q<templateFaces.length → ∀ a b : Fin 3,
      let z := HGT.corner (h1FaceAt q) a.val
      let w := HGT.corner (h1FaceAt q) b.val
      2*dot (sub (p w) (p z)) (sub (u q w) (u q z))=(H w-H z)*(H w-H z))
    (z : Nat) (hz : IsHelper z) (w : Nat) (hw : w∈h1Neighbours z) :
    SectionI.Fib.Hol.EdgeCompat p u h1LeftFace z w := by
  obtain ⟨hl,a,b,hab,ha,hb⟩ := h1_spoke_face z hz w hw _ (Or.inl rfl)
  obtain ⟨hr,c,d,_,hc,hd⟩ := h1_spoke_face z hz w hw _ (Or.inr rfl)
  apply SectionI.Fib.Hol.compat_of_strain p u h1LeftFace H z w
  · have he := hinge_length_nonzero _ _ _
      (hingeView_nondegenerate (h1FaceTriangle p _) a b hab (hn _ hl))
    simpa only [hingeView,h1_face_triangle_corner,ha,hb] using he
  · simpa only [ha,hb] using hs _ hl a b
  · simpa only [hc,hd] using hs _ hr c d

theorem h1_spoke_faces_ne (z : Nat) (hz : IsHelper z) (w : Nat) (hw : w∈h1Neighbours z) :
    h1LeftFace z w≠h1LeftFace w z := by
  have hh := List.all_eq_true.mp h1NeighbourChecks z (List.mem_range'_1.mpr ⟨hz.1,hz.2⟩)
  simp only [h1NeighbourCheck,Bool.and_eq_true,List.all_eq_true] at hh
  have hi := (hh.2 w hw).2
  simp only [h1IncidenceCheck,Bool.and_eq_true,decide_eq_true_eq] at hi
  intro he
  exact hi.1.1.1.1.2 (congrArg (fun k => templateFaces.getD k (0,0,0)) he)

theorem h1_label_in_face (t : Nat × Nat × Nat) (c : Fin 3) : mem3 t (Labels.labelAt t c) := by
  rcases SectionI.Fib.CP.fin3 c with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

noncomputable section
theorem h1_actual_spoke_glued (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (ord : Nat → Order) (hord : ExteriorOrderLabels x mask ord)
    (U : Nat → Fin 3 → Point Rat)
    (hU : FieldGlued (trF (Labels.mesh x) mask)
      (DeterministicTreeChecker.parent (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.left (trIn (Labels.mesh x) mask))
      (DeterministicTreeChecker.right (trIn (Labels.mesh x) mask)) U)
    (s t : Triangle Rat) (j : Nat) (hj : j<13)
    (z : Nat) (hz : IsHelper z) (w : Nat) (hw : w∈h1Neighbours z)
    (hk : KeptM (srcN x) mask (guardLabel (srcN x) j z) (guardLabel (srcN x) j w)) :
    let u := h1GuardUField j (exteriorFrameField s t x mask ord U)
    u (h1LeftFace z w) z=u (h1LeftFace w z) z ∧ u (h1LeftFace z w) w=u (h1LeftFace w z) w := by
  intro u
  let N := srcN x
  let f := h1LeftFace z w
  let g := h1LeftFace w z
  let F := externalFace N (guardOff j+f)
  let G := externalFace N (guardOff j+g)
  let V := exteriorFrameField s t x mask ord U
  obtain ⟨hf,a,b,_,ha,hb⟩ := h1_spoke_face z hz w hw f (Or.inl rfl)
  obtain ⟨hg,c,d,_,hc,hd⟩ := h1_spoke_face z hz w hw g (Or.inr rfl)
  have labels (q k v) (hq : q<templateFaces.length) (h : HGT.corner (h1FaceAt q) k.val=v) :
      Labels.labelAt (externalFace N (guardOff j+q)) ((h1MeshOrder j).index k)=guardLabel N j v := by
    rw [h1_mesh_corner N j q hj hq,h]
  have fz := labels f a z hf ha
  have fw := labels f b w hf hb
  have gz := labels g c z hg hc
  have gw := labels g d w hg hd
  have member (q) (hq : q<templateFaces.length) : externalFace N (guardOff j+q)∈guardFaces N j := by
    rw [guard_faces_as_indices N j hj]
    exact List.mem_map.mpr ⟨_,h1_local_guard_face j q hj hq,rfl⟩
  have fi := external_face_index N (guardOff j+f) (localGuard_bound j hj _ (h1_local_guard_face j f hj hf))
  have gi := external_face_index N (guardOff j+g) (localGuard_bound j hj _ (h1_local_guard_face j g hj hg))
  have hfg : F≠G := by
    intro he
    have hi := congrArg (fun v => (extFaces N).idxOf v) he
    change (extFaces N).idxOf (externalFace N (guardOff j+f))=(extFaces N).idxOf (externalFace N (guardOff j+g)) at hi
    rw [fi,gi] at hi
    exact h1_spoke_faces_ne z hz w hw (Nat.add_left_cancel hi)
  have hrw := (h1_guard_neighbours z hz).2.2.2 w hw
  have hzw : guardLabel N j z≠guardLabel N j w :=
    fun h => hrw.2.2.1 (guardLabel_inj N j hj hz.2 hrw.1 h)
  have adj : Dual.Adj mem3 (KeptM N mask) (· ∈guardFaces N j) F G := by
    refine ⟨member f hf,member g hg,hfg,_,_,hzw,?_,?_,?_,?_,hk⟩
    · exact fz ▸ h1_label_in_face F _
    · exact fw ▸ h1_label_in_face F _
    · exact gz ▸ h1_label_in_face G _
    · exact gw ▸ h1_label_in_face G _
  have step (v : Nat) (i k : Fin 3)
      (hi : HGT.corner (h1FaceAt f) i.val=v) (hj' : HGT.corner (h1FaceAt g) k.val=v) :
      u f v=u g v := by
    have he := h1_guard_field_kept x src hx mask hr ord hord U hU s t j hj F G adj
      ((h1MeshOrder j).index i) ((h1MeshOrder j).index k)
      ((labels f i v hf hi).trans (labels g k v hg hj').symm)
    change V ((extFaces N).idxOf (externalFace N (guardOff j+f))) _ =
      V ((extFaces N).idxOf (externalFace N (guardOff j+g))) _ at he
    rw [fi,gi] at he
    change h1GuardUField j V f v=h1GuardUField j V g v
    calc
      _ = V (guardOff j+f) ((h1MeshOrder j).index i) := hi ▸ h1_local_corner_value j f hf V i
      _ = _ := he
      _ = _ := hj' ▸ (h1_local_corner_value j g hg V k).symm
  exact ⟨step z a c ha hc,step w b d hb hd⟩
end
end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_actual_spoke_glued
