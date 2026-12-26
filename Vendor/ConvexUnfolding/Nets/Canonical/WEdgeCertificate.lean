module

public import ConvexUnfolding.Nets.Canonical.WAxisScale
public import ConvexUnfolding.Nets.Canonical.WContactGauge
public import ConvexUnfolding.Nets.Canonical.WPhysicalMargins

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Certified strict cells in the actual developed W assemblies

A positive integer comparison exceeds the physical body threshold.
When the reference comparison vanishes, the attached packed row exceeds
the first-order threshold on the physical field of the same face records.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.SectionI.PropW.BindData ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

private theorem w_int_gap (z : Int) (D C v : Rat) (hd : 0<D) (hc : C<1/(D*D)) (hv : (z:Rat)=D*D*v)
    (hz : 0<z) : C<v := by
  have hD := Rat.mul_pos hd hd
  have h1 : (1:Rat)≤(z:Rat) := (Rat.intCast_le_intCast.mpr (show (1:Int)≤z by omega))
  have he : (1/(D*D))*(D*D)=1 := by have := Rat.ne_of_gt hD; grind
  have hc' := Rat.mul_lt_mul_of_pos_right hc hD
  rw [he] at hc'
  exact (Rat.mul_lt_mul_left hD).mp (by rw [← hv]; grind)

theorem w_edge_thresholds (C Γ : Rat) (T : Nat) (hT : 0<T) (hC : C<1/power 3500)
    (hΓ : Γ<wVScale*(rowMargin T/2)) : C<1/((denB:Rat)*denB) ∧ Γ<rowMargin T/2 := by
  have hb : 1/power 3500≤1/((denB:Rat)*denB) := by decide +kernel
  have hw : wVScale≤1 := by decide +kernel
  have hm := rowMargin_pos T hT
  have hM : 0≤rowMargin T/2 := by grind
  have hg := Rat.mul_le_mul_of_nonneg_right hw hM
  rw [Rat.one_mul] at hg
  grind

theorem w_edge_certified (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o)
    (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x d.part) (viewPoint x (canonicalA x d.part) (canonicalG x) o) L)
    (hU : FirstOrderField (canonicalInput x d.part).length (DeterministicTreeChecker.parent (canonicalInput x d.part))
      (DeterministicTreeChecker.left (canonicalInput x d.part)) (DeterministicTreeChecker.right (canonicalInput x d.part))
      L (viewHeight x (canonicalA x d.part) (canonicalG x) o) U)
    (C Γ : Rat) (hc : CorTF (canonicalInput x d.part).length X L U (AdmW 4) C Γ)
    (hC : C<1/((denB:Rat)*denB)) (hΓ : Γ<rowMargin (srcT x)/2)
    (a b i j tag : Nat) (ha : a<d.n) (hb : b<d.n) (na : a<2048) (nb : b<2048)
    (hi : i<3) (hj : j<3) (ht : tag<12)
    (h : let z := isd (wNearAxis d.fc a b (tag+2)) (pt (cid d.fc a i)) (pt (cid d.fc b j))
      0<z ∨ (z=0 ∧ rowMargin (srcT x)/2<rowC d.fc
        (fieldAt d.fc d.steps (wSelectedHeight x o)) (wPackedRow a b i j tag))) :
    0<wAxisValue (wNatPosition (wPhysicalDevelopment d L X)) a b tag i j := by
  let P := wNatPosition (wPhysicalTriangle d.fc)
  let V := wNatVector (wPhysicalField d L U)
  let D : Rat := denB
  let z := isd (wNearAxis d.fc a b (tag+2)) (pt (cid d.fc a i)) (pt (cid d.fc b j))
  have hd : 0<D := by decide +kernel
  have hw : (z:Rat)=D*D*wAxisValue P a b tag i j := (w_integer_axis_value d.fc a b i j tag).symm.trans
    (w_area_scale D (cpt d.fc) P (w_layout_raw_positions d.fc) a b tag i j hi hj)
  apply w_cort_axis d.n _ _ _ C Γ (w_selected_cort x src hx o d X L U hL hU C Γ hc) a b tag i j ha hb
  rcases h with h|⟨h0,hs⟩
  · exact Or.inl (w_int_gap z D C _ hd hC hw h)
  · have e : z=0 := h0
    rw [e] at hw
    have hp : wAxisValue P a b tag i j=0 :=
      (Rat.mul_eq_zero.mp hw.symm).resolve_left (Rat.ne_of_gt (Rat.mul_pos hd hd))
    obtain ⟨hA,hB,_⟩ := w_unpack_row a b i j tag na nb hi hj ht
    have hz := w_packed_base_zero d.fc a b i j tag na nb hi hj ht h0
    have hl := w_profile_physical_row x src hx o d L U hL hU _ (by rwa [hA]) (by rwa [hB]) hz hs
    rw [w_packed_diff d.fc _ a b i j tag na nb hi hj ht,
      w_diff_scale D (Rat.ne_of_gt hd) (cpt d.fc) P (wSelectedField d L U) V
        (w_layout_raw_positions d.fc) (w_layout_raw_fields x o d L U) a b tag i j hi hj] at hl
    exact Or.inr ⟨hp,by change Γ<wAxisDiff P V a b tag i j; grind⟩

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_edge_certified
