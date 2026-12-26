module

public import ConvexUnfolding.Nets.Tables.H1CutBoundary
public import ConvexUnfolding.Nets.Tables.RootFixedStrain

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The rotation sum for the pulled-back field is exactly the curvature computed
in the archived template star order. This local identity handles both
orientations and uses the edge strain of the actual field on each triangle.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.H1Cert
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.PropW

def h1FaceAt (q : Nat) := templateFaces.getD q (0,0,0)

def h1FanPairs (z : Nat) := (h1Neighbours z).map fun w => (h1FaceAt (h1LeftFace w z),h1FaceAt (h1LeftFace z w))

set_option maxRecDepth 20000 in
theorem h1_fan_pairs_checked : (List.range' 3 68).all (fun z =>
    Ext.rot1 (h1FanPairs z) == cycPairs (h1Star z))=true := by decide +kernel

private theorem h1_face_corner_exists (f : Nat × Nat × Nat) (w : Nat) (hw : h1HasLabel f w=true) :
    ∃ k : Fin 3, HGT.corner f k.val=w := by
  simp only [h1HasLabel,Bool.or_eq_true,beq_iff_eq] at hw
  rcases hw with (h|h)|h
  · exact ⟨0,h.symm⟩
  · exact ⟨1,h.symm⟩
  · exact ⟨2,h.symm⟩

theorem h1_spoke_face (z : Nat) (hz : IsHelper z) (w : Nat) (hw : w∈h1Neighbours z)
    (q : Nat) (hq : q=h1LeftFace z w ∨ q=h1LeftFace w z) :
    q<templateFaces.length ∧ ∃ a b : Fin 3, a≠b ∧ HGT.corner (h1FaceAt q) a.val=z ∧ HGT.corner (h1FaceAt q) b.val=w := by
  have hc := List.all_eq_true.mp h1NeighbourChecks z (List.mem_range'_1.mpr ⟨hz.1,hz.2⟩)
  simp only [h1NeighbourCheck,Bool.and_eq_true,List.all_eq_true] at hc
  have hi := (hc.2 w hw).2
  simp only [h1IncidenceCheck,Bool.and_eq_true,decide_eq_true_eq] at hi
  obtain ⟨⟨⟨⟨⟨⟨⟨hzw,hl⟩,hr⟩,hne⟩,hfz⟩,hfw⟩,hgz⟩,hgw⟩ := hi
  have step (t : Nat × Nat × Nat) (h1 : h1HasLabel t z=true) (h2 : h1HasLabel t w=true) :
      ∃ a b : Fin 3,a≠b ∧ HGT.corner t a.val=z ∧ HGT.corner t b.val=w := by
    obtain ⟨a,ha⟩ := h1_face_corner_exists _ _ h1
    obtain ⟨b,hb⟩ := h1_face_corner_exists _ _ h2
    exact ⟨a,b,fun he => hzw (by subst b; exact ha.symm.trans hb),ha,hb⟩
  rcases hq with rfl|rfl
  · exact ⟨hl,step _ hfz hfw⟩
  · exact ⟨hr,step _ hgz hgw⟩

def h1FaceTriangle (p : Nat → Q2) (q : Nat) : Triangle Rat :=
  let t := h1FaceAt q
  ⟨p t.1,p t.2.1,p t.2.2⟩

theorem h1_face_triangle_corner (p : Nat → Q2) (q : Nat) (k : Fin 3) :
    corner (h1FaceTriangle p q) k = p (HGT.corner (h1FaceAt q) k.val) := by
  rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> rfl

theorem h1_field_curvature (p : Nat → Q2) (h : Nat → Rat) (u : Nat → Nat → Q2)
    (hn : ∀ q, q<templateFaces.length → Nondegenerate (h1FaceTriangle p q))
    (hs : ∀ q, q<templateFaces.length → ∀ a b : Fin 3,
      let z := HGT.corner (h1FaceAt q) a.val
      let w := HGT.corner (h1FaceAt q) b.val
      2*dot (sub (p w) (p z)) (sub (u q w) (u q z))=(h w-h z)*(h w-h z))
    (z : Nat) (hz : IsHelper z) :
    Hol.kap p u h1LeftFace z (h1Neighbours z) = starCurv p (h1Star z) h := by
  let g := fun q => gradient p h (h1FaceAt q)
  let v := fun q (k : Fin 3) => u q (HGT.corner (h1FaceAt q) k.val)
  let rot := fun q => Fib.strainRotation (h1FaceTriangle p q) (v q) (g q)
  have dotg (q : Nat) (hq : q<templateFaces.length) (a b : Fin 3) :
      dot (g q) (sub (corner (h1FaceTriangle p q) b) (corner (h1FaceTriangle p q) a))=
        h (HGT.corner (h1FaceAt q) b.val)-h (HGT.corner (h1FaceAt q) a.val) := by
    rw [h1_face_triangle_corner,h1_face_triangle_corner]
    exact HGT.gradient_dot_corners p h _ (hn q hq) a.val b.val a.isLt b.isLt
  have dotW (w : Nat) (hw : w∈h1Neighbours z) (q : Nat) (hq : q=h1LeftFace z w ∨ q=h1LeftFace w z) :
      dot (g q) (sub (p w) (p z))=h w-h z := by
    obtain ⟨hlt,a,b,_,ha,hb⟩ := h1_spoke_face z hz w hw q hq
    simpa only [h1_face_triangle_corner,ha,hb] using dotg q hlt a b
  rw [Hol.kap_gradient p u h1LeftFace z (h1Neighbours z) (h1_guard_neighbours z hz).2.2.1 g rot]
  · rw [ConvexUnfolding.SectionK.RootHelpers.lsum_half]
    let G := fun fg : (Nat × Nat × Nat) × (Nat × Nat × Nat) => det2 (gradient p h fg.1) (gradient p h fg.2)
    have hmap : ((h1Neighbours z).map (fun w => det (g (h1LeftFace w z)) (g (h1LeftFace z w)))) =
      (h1FanPairs z).map G := by simp only [h1FanPairs,List.map_map,Function.comp_def,G,g,det,det2]
    have hrot := beq_iff_eq.mp (List.all_eq_true.mp h1_fan_pairs_checked z (List.mem_range'_1.mpr ⟨hz.1,hz.2⟩))
    rw [hmap,← qsum_rotate1 G (h1FanPairs z),hrot]
    rfl
  · intro w hw
    obtain ⟨hql,a,b,hab,ha,hb⟩ := h1_spoke_face z hz w hw (h1LeftFace z w) (Or.inl rfl)
    have hd := hn _ hql
    have he := hinge_length_nonzero _ _ _ (hingeView_nondegenerate _ a b hab hd)
    simpa only [hingeView,h1_face_triangle_corner,ha,hb] using he
  · intro w hw q hq
    obtain ⟨hql,a,b,_,ha,hb⟩ := h1_spoke_face z hz w hw q hq
    have hdec := Fib.face_strain_difference (h1FaceTriangle p q) (v q)
      (fun k => h (HGT.corner (h1FaceAt q) k.val)) (g q) (hn q hql)
      (fun i k => by simpa only [v,h1_face_triangle_corner] using hs q hql i k) (dotg q hql) a b
    simpa only [v,rot,h1_face_triangle_corner,ha,hb] using hdec
  · intro w hw
    exact (dotW w hw _ (Or.inl rfl)).trans (dotW w hw _ (Or.inr rfl)).symm

end ConvexUnfolding.SectionJ.Registered
#print axioms ConvexUnfolding.SectionJ.Registered.h1_field_curvature
