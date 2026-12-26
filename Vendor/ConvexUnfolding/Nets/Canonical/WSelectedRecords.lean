module

public import ConvexUnfolding.Nets.Canonical.WTableHinge
public import ConvexUnfolding.Nets.Canonical.WRawHinge
public import ConvexUnfolding.Nets.Canonical.WActualFieldBounds

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# One W corner ordering for the selected physical positions, heights, and fields
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatBind ConvexUnfolding.SectionI.PropW.FlatSep

noncomputable section

def wRecord (x : W) (part : List Nat) (loc : Nat → Nat) (i : Nat) : Nat :=
  fullViewRecord x part (Ext.phiN (srcN x) (loc i))

def wRecordOrder (x : W) (part : List Nat) (loc : Nat → Nat) (fc : Nat → Tri3) (i : Nat) (p : Order) : Prop :=
  ∀ k : Fin 3, viewLabel x (canonicalA x part) (canonicalG x) (wRecord x part loc i) k=
    wOriginalLabel x (cid fc i (p.index k).val)

def wOrderA (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (i : Nat) : Order :=
  if hi : i<1750 then Classical.choose (w_a_record_order x src hx i hi) else .abc

def wOrderB (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (i : Nat) : Order :=
  if hi : i<49 then Classical.choose (w_b_record_order x src hx i hi) else .abc

theorem w_order_A (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (i : Nat) (hi : i<1750) :
    wRecordOrder x (wPartA x) locA fcA i (wOrderA x src hx i) := by
  rw [wOrderA,dif_pos hi]
  exact Classical.choose_spec (w_a_record_order x src hx i hi)

theorem w_order_B (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (i : Nat) (hi : i<49) :
    wRecordOrder x (wPartB x) locB fcB i (wOrderB x src hx i) := by
  rw [wOrderB,dif_pos hi]
  exact Classical.choose_spec (w_b_record_order x src hx i hi)

def wPullRecord (r : Nat → Nat) (p : Nat → Order) (L : Nat → Triangle Rat) (i : Nat) : Triangle Rat :=
  permute (p i).inverse (L (r i))

theorem w_selected_record_height (x : W) (o : SectionD.BinarySourceAssembly.Output) (part : List Nat)
    (fc : Nat → Tri3) (loc : Nat → Nat) (i : Nat) (p : Order) (hp : wRecordOrder x part loc fc i p) (k : Fin 3) :
    viewHeight x (canonicalA x part) (canonicalG x) o (wRecord x part loc i) (p.inverse.index k)=
      wSelectedHeight x o (cid fc i k.val) := by
  unfold viewHeight wSelectedHeight
  rw [hp,inverse_index]

theorem w_selected_record_metric (x : W) (o : SectionD.BinarySourceAssembly.Output)
    (part : List Nat) (fc : Nat → Tri3) (loc : Nat → Nat) (i piece : Nat) (p : Nat → Order)
    (hp : wRecordOrder x part loc fc i (p i)) (hr : wRecord x part loc i<(canonicalInput x part).length)
    (L : Nat → Triangle Rat) (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x part)
      (viewPoint x (canonicalA x part) (canonicalG x) o) L)
    (hP : ∀ k, k<3 → flatQ (pt (cid fc i k))=pieceMap piece (Ext.refP o (wOriginalLabel x (cid fc i k))))
    (a b : Fin 3) :
    sq (sub (corner (wPullRecord (wRecord x part loc) p L i) b) (corner (wPullRecord (wRecord x part loc) p L i) a))=
      sq (sub (corner (wPhysicalTriangle fc i) b) (corner (wPhysicalTriangle fc i) a)) := by
  simp only [wPullRecord,corner_permute,w_phys_corner,wFlatPoint,hP b.val b.isLt,hP a.val a.isLt,w_piece_metric]
  have hh := hL.2.1 _ hr ((p i).inverse.index a) ((p i).inverse.index b)
  simp only [viewPoint] at hh
  rw [hp ((p i).inverse.index b),hp ((p i).inverse.index a)] at hh
  simp only [inverse_index] at hh
  exact hh

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_selected_record_metric
