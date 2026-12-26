module

public import ConvexUnfolding.Nets.Canonical.WParameters
public import ConvexUnfolding.Nets.Canonical.SourceWindow
public import ConvexUnfolding.Nets.PropW.FlatBind

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The canonical W table corners at the selected reference

Assembly A includes both of its source faces. On those faces, compact vertex
285 is at the center of the actual first source sample for every input.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionI.PropW.FlatSep ConvexUnfolding.SectionI.PropW.FlatBind
open ConvexUnfolding.SectionC

noncomputable section

def wNominalPoint (j : Nat) : Rat × Rat :=
  if j=901 then (1/2,SourcePlacement.centerY) else Con.RefSem.footTable j

theorem w_selected_point (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i : Nat) :
    Ext.refP o (wOriginalLabel x i)=wNominalPoint (labOf i) := by
  unfold wOriginalLabel wNominalPoint
  by_cases h : labOf i=901
  · simp only [h,ite_true]
    have hro : referenceOf Con.relief x (SectionB.FiniteSchedule.compressionBits (H x))
        (1/DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (H x)))=some o := hr
    obtain ⟨_,_,_,_,hN,_,_,_,_⟩ := Con.source_link x src hx _ _ o hro
    have hp := Fib.SPos.refP_source H x src hx o hr 0 hN
    simpa only [Nat.add_zero,SourcePlacement.literalSourceY_eq,SourcePlacement.sourceY_first] using hp
  · simp only [if_neg h]
    exact FlatBind.refP_shift H x src hx o hr _

def wCornerLabels (fc lbl : Nat → Tri3) (i : Nat) : Bool :=
  (List.range 3).all fun k => decide (labOf (cid fc i k)=cornerId (lbl i) k) &&
    decide (cornerId (lbl i) k<901)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem w_lab_b : (List.range 49).all (wCornerLabels fcB labB)=true := by decide +kernel
private theorem w_lab_a0 : (List.range' 0 256).all (wCornerLabels fcA labA)=true := by decide +kernel
private theorem w_lab_a1 : (List.range' 256 256).all (wCornerLabels fcA labA)=true := by decide +kernel
private theorem w_lab_a2 : (List.range' 512 256).all (wCornerLabels fcA labA)=true := by decide +kernel
private theorem w_lab_a3 : (List.range' 768 256).all (wCornerLabels fcA labA)=true := by decide +kernel
private theorem w_lab_a4 : (List.range' 1024 256).all (wCornerLabels fcA labA)=true := by decide +kernel
private theorem w_lab_a5 : (List.range' 1280 256).all (wCornerLabels fcA labA)=true := by decide +kernel
private theorem w_lab_a6 : (List.range' 1536 212).all (wCornerLabels fcA labA)=true := by decide +kernel

theorem w_lab_a (i : Nat) (hi : i<1748) : wCornerLabels fcA labA i=true := by
  by_cases h0 : i<256
  · exact List.all_eq_true.mp w_lab_a0 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1 : i<512
  · exact List.all_eq_true.mp w_lab_a1 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2 : i<768
  · exact List.all_eq_true.mp w_lab_a2 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h3 : i<1024
  · exact List.all_eq_true.mp w_lab_a3 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h4 : i<1280
  · exact List.all_eq_true.mp w_lab_a4 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h5 : i<1536
  · exact List.all_eq_true.mp w_lab_a5 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp w_lab_a6 i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

private theorem w_bind_regular
    (r : Nat) (fc : Nat → Tri3) (info : Nat → Nat × Nat) (loc : Nat → Nat) (lab : Nat → Tri3)
    (i k : Nat) (hk : k<3) (hb : Bound r fc info loc lab i) (hc : wCornerLabels fc lab i=true) :
    flatQ (pt (cid fc i k))=pieceMap (info i).1 (wNominalPoint (labOf (cid fc i k))) := by
  have hl := List.all_eq_true.mp hc k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hl
  rw [hl.1,wNominalPoint,if_neg (by omega)]
  obtain ⟨_,_,_,_,_,_,_,h0,h1,h2⟩ := hb
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2

private theorem w_source_a (i k : Nat) (hi : i=1748 ∨ i=1749) (hk : k<3) :
    flatQ (pt (cid fcA i k))=pieceMap (infoA' i).1 (wNominalPoint (labOf (cid fcA i k))) := by
  rcases hi with rfl|rfl <;> rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem w_a_reference_point (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i k : Nat) (hi : i<1750) (hk : k<3) :
    flatQ (pt (cid fcA i k))=
      pieceMap (infoA' i).1 (Ext.refP o (wOriginalLabel x (cid fcA i k))) := by
  rw [w_selected_point H x src hx o hr]
  by_cases hf : i<1748
  · exact w_bind_regular 0 fcA infoA' locA labA i k hk (bindA i hf) (w_lab_a i hf)
  · exact w_source_a i k (by omega) hk

theorem w_b_reference_point (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (i k : Nat) (hi : i<49) (hk : k<3) :
    flatQ (pt (cid fcB i k))=
      pieceMap (infoB' i).1 (Ext.refP o (wOriginalLabel x (cid fcB i k))) := by
  rw [w_selected_point H x src hx o hr]
  exact w_bind_regular 2 fcB infoB' locB labB i k hk (bindB i hi)
    (List.all_eq_true.mp w_lab_b i (List.mem_range.mpr hi))

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_a_reference_point
#print axioms ConvexUnfolding.SectionJ.Canonical.w_b_reference_point
