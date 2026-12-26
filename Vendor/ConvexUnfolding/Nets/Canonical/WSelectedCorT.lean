module

public import ConvexUnfolding.Nets.Canonical.WSelectedGauge
public import ConvexUnfolding.Nets.Canonical.WCorTSelection
public import ConvexUnfolding.Nets.Unfoldings.RowPullback

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual developed W records in their common physical reference frame

This uses the selected record order, root metric, and exact tree placement
to apply Corollary T directly against the tabulated physical triangles.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.AffineNormalization
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.BindData
open ConvexUnfolding.SectionJ.Development

noncomputable section

def wPhysicalDevelopment {x : W} {o : SectionD.BinarySourceAssembly.Output} (d : WSelectedLayout x o)
    (L X : Nat → Triangle Rat) : Nat → Triangle Rat :=
  let r := wRecord x d.part d.loc
  inverseLayout (wPhysicalTriangle d.fc d.root) (wPullRecord r d.order L d.root) (wPullRecord r d.order X)

def wPhysicalField {x : W} {o : SectionD.BinarySourceAssembly.Output} (d : WSelectedLayout x o)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) : Nat → Fin 3 → Point Rat :=
  let r := wRecord x d.part d.loc
  pulledField (wPhysicalTriangle d.fc d.root) (wPullRecord r d.order L d.root)
    (wPickField r (fun g => (d.order g).inverse) U)

theorem w_selected_cort (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o)
    (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x d.part) (viewPoint x (canonicalA x d.part) (canonicalG x) o) L)
    (hU : FirstOrderField (canonicalInput x d.part).length (DeterministicTreeChecker.parent (canonicalInput x d.part))
      (DeterministicTreeChecker.left (canonicalInput x d.part)) (DeterministicTreeChecker.right (canonicalInput x d.part))
      L (viewHeight x (canonicalA x d.part) (canonicalG x) o) U)
    (C Γ : Rat) (hc : CorTF (canonicalInput x d.part).length X L U (AdmW 4) C Γ) :
    CorTF d.n (wPhysicalDevelopment d L X) (wPhysicalTriangle d.fc) (wPhysicalField d L U) (AdmW 4) C Γ := by
  let r := wRecord x d.part d.loc
  let Q := wPullRecord r d.order L
  let P := wPhysicalTriangle d.fc
  let Y := wPullRecord r d.order X
  let V := wPickField r (fun g => (d.order g).inverse) U
  have hr (g : Nat) (hg : g<d.n) : r g<(canonicalInput x d.part).length :=
    full_view_record_lt x src hx d.part d.isPart _ (d.member g hg)
  have hg : RootGram (P d.root) (Q d.root) := rootGram_of_corner_metrics _ _
    (w_selected_record_metric x o d.part d.fc d.loc d.root (d.piece d.root) d.order
      (d.ordered _ d.rootLt) (hr _ d.rootLt) L hL (d.footprint _ d.rootLt))
  have ht : CorTF d.n Y Q V (AdmW 4) C Γ :=
    w_cort_pick _ d.n r (fun g => (d.order g).inverse) hr X L U C Γ hc
  have ht' := corT_pullback (P d.root) (Q d.root) d.rootND hg d.n Y Q V (AdmW 4) (fun _ h => h.1) C Γ ht
  apply w_cort_reference d.n _ _ _ _ C Γ ht'
  intro g h
  have hh := w_layout_placement x src hx o d L U hL hU g h
  change mapTriangle (inversePoint (P d.root) (Q d.root)) (Q g)=P g
  change Q g=mapTriangle (normalize (P d.root) (Q d.root)) (P g) at hh
  rw [hh]
  cases htri : P g with
  | mk a b c =>
    change Triangle.mk (inversePoint (P d.root) (Q d.root) (normalize (P d.root) (Q d.root) a))
      (inversePoint (P d.root) (Q d.root) (normalize (P d.root) (Q d.root) b))
      (inversePoint (P d.root) (Q d.root) (normalize (P d.root) (Q d.root) c))=_
    rw [inversePoint_normalize _ _ d.rootND hg,inversePoint_normalize _ _ d.rootND hg,
      inversePoint_normalize _ _ d.rootND hg]

theorem w_physical_field (x : W) (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (g : Nat) (k : Fin 3) :
    wSelectedField d L U g k.val=smul (1/(denB:Rat)) (wPhysicalField d L U g k) := by
  simp only [wSelectedField,w_finite_corner]
  rfl

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_selected_cort
