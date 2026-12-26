module

public import ConvexUnfolding.Nets.Canonical.CanonicalViews
public import ConvexUnfolding.Nets.TheoremT.ActualFullReference

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Glued reference footprints and radius for open body views

Literal reference labels supply the footprint and height gluing on the view.
The radius proof uses the existing uniform reference box and the actual
parent-before-child tree; it assumes no separation or acceptance certificate.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
  ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
  ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.SpatialDevelopmentCertificate
  ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionC
  ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule
  ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.MaskAdapter ConvexUnfolding.SectionJ.TheoremT

noncomputable section

def viewTriangle (x : W) (A : List Nat) (g : Edge → Bool)
    (o : SectionD.BinarySourceAssembly.Output) (i : Nat) : Triangle Rat :=
  ⟨viewPoint x A g o i 0,viewPoint x A g o i 1,viewPoint x A g o i 2⟩

theorem viewTriangle_corner (x : W) (A : List Nat) (g : Edge → Bool)
    (o : SectionD.BinarySourceAssembly.Output) (i : Nat) (k : Fin 3) :
    corner (viewTriangle x A g o i) k = viewPoint x A g o i k := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> rfl

theorem viewTriangle_facet (x : W) (A : List Nat) (g : Edge → Bool)
    (o : SectionD.BinarySourceAssembly.Output) (i : Nat) (F : PointwiseStellarAlgebra.Facet)
    (h : ∀ k : Fin 3, Con.refPoint o (viewLabel x A g i k) = spatialCorner (Labels.facetTriangle F) k) :
    viewTriangle x A g o i = facetFootprint F := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change Con.refPoint o (viewLabel x A g i 0)=F.p0 at h0
  change Con.refPoint o (viewLabel x A g i 1)=F.p1 at h1
  change Con.refPoint o (viewLabel x A g i 2)=F.p2 at h2
  unfold viewTriangle viewPoint Ext.refP facetFootprint
  rw [h0,h1,h2]

theorem viewTriangle_glued (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (A : List Nat) (g : Edge → Bool)
    (o : SectionD.BinarySourceAssembly.Output)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hm : MeshValid (bodyView x A g).1)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g)) :
    TreeGlued (viewInput x A g).length (DeterministicTreeChecker.parent (viewInput x A g))
      (DeterministicTreeChecker.left (viewInput x A g))
      (DeterministicTreeChecker.right (viewInput x A g)) (viewTriangle x A g o) := by
  intro i hi0 hi
  have hlink := (view_input_valid x A g hm hr).2.2 i hi0 hi
  have hl := view_labels_glued x src hx A g hA hm hr i hi0 hi
  refine ⟨hlink.1, ?_, ?_⟩
  · change viewPoint x A g o i 0 = corner _ _
    rw [viewTriangle_corner]
    exact congrArg (Ext.refP o) hl.1
  · change viewPoint x A g o i 1 = corner _ _
    rw [viewTriangle_corner]
    exact congrArg (Ext.refP o) hl.2

theorem viewHeight_facet (x : W) (A : List Nat) (g : Edge → Bool)
    (o : SectionD.BinarySourceAssembly.Output) (i : Nat) (F : PointwiseStellarAlgebra.Facet)
    (h : ∀ k : Fin 3, Con.refPoint o (viewLabel x A g i k) = spatialCorner (Labels.facetTriangle F) k) :
    faceA F = viewHeight x A g o i 1 - viewHeight x A g o i 0 ∧
    faceB F = viewHeight x A g o i 2 - viewHeight x A g o i 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change Con.refPoint o (viewLabel x A g i 0)=F.p0 at h0
  change Con.refPoint o (viewLabel x A g i 1)=F.p1 at h1
  change Con.refPoint o (viewLabel x A g i 2)=F.p2 at h2
  unfold faceA faceB viewHeight Ext.refH
  rw [h0,h1,h2]
  exact ⟨rfl,rfl⟩

theorem view_heights_glued (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src) (A : List Nat) (g : Edge → Bool)
    (o : SectionD.BinarySourceAssembly.Output)
    (hA : ∀ a, a ∈ A → a < (Labels.mesh x).faces.length)
    (hm : MeshValid (bodyView x A g).1)
    (hr : RouteValid (bodyView x A g).1 (bodyView x A g).2 (viewRoute x A g))
    (i : Nat) (hi0 : 0 < i) (hi : i < (viewInput x A g).length) :
    viewHeight x A g o i 0 = viewHeight x A g o (DeterministicTreeChecker.parent (viewInput x A g) i)
      (DeterministicTreeChecker.left (viewInput x A g) i) ∧
    viewHeight x A g o i 1 = viewHeight x A g o (DeterministicTreeChecker.parent (viewInput x A g) i)
      (DeterministicTreeChecker.right (viewInput x A g) i) := by
  obtain ⟨h0,h1⟩ := view_labels_glued x src hx A g hA hm hr i hi0 hi
  exact ⟨congrArg (Ext.refH o) h0, congrArg (Ext.refH o) h1⟩

theorem viewPoint_edge_bound (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference Ext.coeffHeight x=some o) (A : List Nat) (g : Edge → Bool)
    (i : Nat) (k l : Fin 3) :
    n1 (sub (viewPoint x A g o i k) (viewPoint x A g o i l)) ≤ 8 := by
  have a := refPoint_box Ext.coeffHeight x src hx o hr (viewLabel x A g i k)
  have b := refPoint_box Ext.coeffHeight x src hx o hr (viewLabel x A g i l)
  have ex := abs_diff_le _ _ _ b.1 a.1
  have ey := abs_diff_le _ _ _ b.2.1 a.2.1
  unfold viewPoint Ext.refP n1 sub
  grind

theorem view_reference_radius (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference Ext.coeffHeight x=some o) (A : List Nat) (g : Edge → Bool)
    (Lay : Nat → Triangle Rat)
    (ht : TreeGlued (viewInput x A g).length (DeterministicTreeChecker.parent (viewInput x A g))
      (DeterministicTreeChecker.left (viewInput x A g)) (DeterministicTreeChecker.right (viewInput x A g)) Lay)
    (h0 : (Lay 0).a=(0,0))
    (hm : ∀ i, i<(viewInput x A g).length → ∀ k l : Fin 3,
      sq (sub (corner (Lay i) k) (corner (Lay i) l)) =
        sq (sub (viewPoint x A g o i k) (viewPoint x A g o i l)))
    (hc : (viewInput x A g).length ≤ 1798+2*srcN x) :
    ∀ i, i<(viewInput x A g).length →
      n1 (Lay i).a≤16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N)) ∧
      n1 (Lay i).b≤16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N)) ∧
      n1 (Lay i).c≤16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N)) := by
  have he : ∀ i, i<(viewInput x A g).length → ∀ k : Fin 3,
      n1 (sub (corner (Lay i) k) (Lay i).a)≤16 := by
    intro i hi k
    exact n1_le_16_of_sq _ _ (hm i hi k 0) (viewPoint_edge_bound x src hx o hr A g i k 0)
  have hb := tree_radius16 _ _ _ _ Lay ht h0 he
  have hf : (viewInput x A g).length < 2^bitLength (1799+2*(schedP Ext.coeffHeight x o).N) := by
    have hp := Fib.HSchedule.lt_two_pow_bitLength (1799+2*(schedP Ext.coeffHeight x o).N)
    have hn : (schedP Ext.coeffHeight x o).N=srcN x := rfl
    rw [hn] at hp ⊢
    omega
  have hfc := natCast_le_power _ _ hf
  intro i hi
  have ha := hb i hi 0
  have hbb := hb i hi 1
  have hcc := hb i hi 2
  change n1 (Lay i).a≤_ at ha
  change n1 (Lay i).b≤_ at hbb
  change n1 (Lay i).c≤_ at hcc
  exact ⟨by grind,by grind,by grind⟩

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.viewTriangle_glued
#print axioms ConvexUnfolding.SectionJ.Canonical.view_reference_radius
