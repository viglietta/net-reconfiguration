module

public import ConvexUnfolding.Nets.Canonical.CanonicalViews
public import ConvexUnfolding.Nets.Canonical.RowMargin
public import ConvexUnfolding.Nets.Canonical.WVirtualWeights
public import ConvexUnfolding.Nets.TheoremT.S6

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Corollary T reserves for the actual canonical W comparisons

The zeroth-order reserve is below `2⁻³⁵⁰⁰`. The first-order reserve is
below the selected W margin even after the virtual-axis factor `2⁻¹³⁰`.
These comparisons hold for every positive source count and target.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionB.FiniteSchedule
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionI.H1Cert.Hub

noncomputable section

theorem w_side_threshold (H N T : Nat) :
    SectionI.Fib.FwdD.deltaRef (rowGapExponent H) (compressionBits H) H N T≤1/power 3500 := by
  refine Rat.le_trans Std.min_le_right (one_div_anti _ _ (power_pos 3500) (power_mono _ _ ?_))
  unfold rowGapExponent reliefExponent
  omega

theorem w_virtual_threshold (H N T : Nat) (hN : 0<N) (hT : 0<T) :
    SectionI.Fib.FwdN.muStar (rowGapExponent H) (compressionBits H) N T≤wVScale*(rowMargin T/2) := by
  have ht : (0:Rat)<(T:Rat) := Rat.natCast_pos.mpr hT
  have hn : (1:Rat)≤(N:Rat) := by have h := Rat.natCast_le_natCast.mpr hN; simpa using h
  let v := (T:Rat)*(T:Rat)
  have hv : 0<v := Rat.mul_pos ht ht
  have h0 : 2128≤863+compressionBits H := by
    unfold compressionBits rowGapExponent reliefExponent
    omega
  have h1 := Rat.mul_le_mul_of_nonneg_right (power_mono _ _ h0) (Rat.le_of_lt hv)
  have h2 := Rat.mul_le_mul_of_nonneg_right hn (Rat.le_of_lt hv)
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (power_nonneg (863+compressionBits H))
  have he : 1/(power 2128*v)=wVScale*(rowMargin T/2) := by
    have hc : 1/power 2128=wVScale*(PropW.muC/2) := by decide +kernel
    unfold rowMargin
    dsimp only [v]
    simp only [Rat.div_def,Rat.one_mul,Rat.inv_mul_rev] at hc ⊢
    rw [hc]
    grind
  rw [← he]
  refine Rat.le_trans (Rat.le_trans Std.min_le_right Std.min_le_left) ?_
  exact one_div_anti _ _ (Rat.mul_pos (power_pos _) hv) (Rat.le_trans h1 (by simpa only [Rat.one_mul] using h3))

theorem w_canonical_thresholds (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference Ext.coeffHeight x=some o)
    (part : List Nat) (hp : part∈parts x) :
    let I := canonicalInput x part
    let Rr := 16*power (bitLength (1799+2*(schedP Ext.coeffHeight x o).N))
    SectionI.Fib.CT.C5 Ext.coeffHeight x o 4 Rr (I.length-1)<1/power 3500 ∧
      SectionI.Fib.CT.G Ext.coeffHeight x o<wVScale*(rowMargin (srcT x)/2) := by
  intro I Rr
  have hD := body7_depth_bound Ext.coeffHeight x o I.length (canonical_count x src hx part hp).2.2
  have hR : 0≤Rr := Rat.mul_nonneg (by decide) (power_nonneg _)
  have hh := thresholds_con7 Ext.coeffHeight x src hx o hr 4 Rr (I.length-1)
    (by decide) (by decide) hR Rat.le_refl hD
  have hN := PropW.LocalComb.srcN_pos x src hx
  have hT : 0<srcT x := by rw [Interface.srcT_of_parse hx]; exact ReliefSelection.sourceT_pos src hx
  have hC : SectionI.Fib.CT.C5 Ext.coeffHeight x o 4 Rr (I.length-1)<sideGap x := hh.1
  have hG : SectionI.Fib.CT.G Ext.coeffHeight x o<rowGap x := hh.2
  have hC' : sideGap x≤1/power 3500 := w_side_threshold _ _ _
  have hG' : rowGap x≤wVScale*(rowMargin (srcT x)/2) := w_virtual_threshold _ _ _ hN hT
  grind

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_canonical_thresholds
