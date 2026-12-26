module

public import ConvexUnfolding.Nets.Canonical.WRecordBinding
public import ConvexUnfolding.Nets.TheoremT.TableGeometry

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Intrinsic metrics of the W layouts on the actual canonical records
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.AffineNormalization
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.FlatBind
open ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.MaskPermutation

noncomputable section

private theorem w_reflect_conversion (a b p : Point Rat) :
    reflQ a b p=Ext.reflectPt a (Ext.sub2 b a) p := by
  unfold reflQ Ext.reflectPt Ext.add2 Ext.sub2 Ext.scale2 Ext.dot2
  apply Prod.ext <;> simp only [] <;> grind

theorem w_rim_metric (a b p q : Point Rat) : sq (sub (reflQ a b p) (reflQ a b q))=sq (sub p q) := by
  by_cases he : sq (sub b a)=0
  · have hba : b=a := (sub_zero_iff b a).mp ((sq_zero_iff (sub b a)).mp he)
    rw [hba]
    unfold reflQ sq dot sub
    grind
  · rw [w_reflect_conversion,w_reflect_conversion]
    exact TheoremT.reflect_squared_distance _ _ _ _ he

theorem w_piece_metric (j : Nat) (p q : Point Rat) :
    sq (sub (pieceMap j p) (pieceMap j q))=sq (sub p q) := by
  by_cases hj : j=0
  · simp only [pieceMap,hj,ite_true]
  · simpa only [pieceMap,hj,ite_false] using w_rim_metric
      (Con.RefSem.footTable (rimOf j).1) (Con.RefSem.footTable (rimOf j).2) p q

def wFlatPoint (fc : Nat → Tri3) (g : Nat) (k : Fin 3) : Point Rat := flatQ (pt (cid fc g k.val))

theorem w_a_layout_metric (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) (hi : i<1750) :
    let part := wPartA x
    let r := fullViewRecord x part (Ext.phiN (srcN x) (locA i))
    ∃ p : Order, ∀ k l : Fin 3, sq (sub (wFlatPoint fcA i (p.index l)) (wFlatPoint fcA i (p.index k)))=
      sq (sub (viewPoint x (canonicalA x part) (canonicalG x) o r l)
        (viewPoint x (canonicalA x part) (canonicalG x) o r k)) := by
  intro part r
  obtain ⟨p,hp⟩ := w_a_record_data H x src hx o hr i hi
  refine ⟨p,?_⟩
  intro k l
  unfold wFlatPoint
  rw [(hp l).1,(hp k).1,w_piece_metric]

theorem w_b_layout_metric (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) (hi : i<49) :
    let part := wPartB x
    let r := fullViewRecord x part (Ext.phiN (srcN x) (locB i))
    ∃ p : Order, ∀ k l : Fin 3, sq (sub (wFlatPoint fcB i (p.index l)) (wFlatPoint fcB i (p.index k)))=
      sq (sub (viewPoint x (canonicalA x part) (canonicalG x) o r l)
        (viewPoint x (canonicalA x part) (canonicalG x) o r k)) := by
  intro part r
  obtain ⟨p,hp⟩ := w_b_record_data H x src hx o hr i hi
  refine ⟨p,?_⟩
  intro k l
  unfold wFlatPoint
  rw [(hp l).1,(hp k).1,w_piece_metric]

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_piece_metric
#print axioms ConvexUnfolding.SectionJ.Canonical.w_a_layout_metric
#print axioms ConvexUnfolding.SectionJ.Canonical.w_b_layout_metric
