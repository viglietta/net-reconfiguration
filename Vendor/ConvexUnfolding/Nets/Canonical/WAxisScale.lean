module

public import ConvexUnfolding.Nets.Canonical.WPackedAxis
public import ConvexUnfolding.Nets.Canonical.WSelectedCorT

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The exact area and row scales of an edge axis

Integer reference positions are scaled by the denominator of the physical
layout. Pulled-back field vectors have its reciprocal scale, so their
first-order row has exactly the original physical magnitude.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.BindData

noncomputable section

def wNatPosition (X : Nat → Triangle Rat) (g k : Nat) := corner (X g) (wFiniteCorner k)
def wNatVector (V : Nat → Fin 3 → Point Rat) (g k : Nat) := V g (wFiniteCorner k)

theorem w_area_scale (D : Rat) (Q P : Nat → Nat → Point Rat)
    (h : ∀ g k, k<3 → Q g k=smul D (P g k)) (a b tag i j : Nat) (hi : i<3) (hj : j<3) :
    wAxisValue Q a b tag i j=D*D*wAxisValue P a b tag i j := by
  let f := if tag/6=0 then a else b
  let k := tag/2%3
  have hk : k<3 := Nat.mod_lt _ (by decide)
  have hl : (k+1)%3<3 := Nat.mod_lt _ (by decide)
  dsimp only [wAxisValue]
  rw [h f _ hl,h f k hk,h b j hj,h a i hi]
  unfold sub smul pdet
  grind

theorem w_diff_scale (D : Rat) (hd : D≠0) (Q P V U : Nat → Nat → Point Rat)
    (hp : ∀ g k, k<3 → Q g k=smul D (P g k)) (hu : ∀ g k, k<3 → V g k=smul (1/D) (U g k))
    (a b tag i j : Nat) (hi : i<3) (hj : j<3) :
    wAxisDiff Q V a b tag i j=wAxisDiff P U a b tag i j := by
  let f := if tag/6=0 then a else b
  let k := tag/2%3
  have hk : k<3 := Nat.mod_lt _ (by decide)
  have hl : (k+1)%3<3 := Nat.mod_lt _ (by decide)
  dsimp only [wAxisDiff]
  rw [hp f _ hl,hp f k hk,hp b j hj,hp a i hi,hu f _ hl,hu f k hk,hu b j hj,hu a i hi]
  have he : D*(1/D)=1 := by grind
  simp only [compRow,sub,smul,pdet]
  grind

theorem w_cort_axis (n : Nat) (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (C Γ : Rat)
    (hc : CorTF n X L U (AdmW 4) C Γ) (a b tag i j : Nat) (ha : a<n) (hb : b<n)
    (h : C<wAxisValue (wNatPosition L) a b tag i j ∨
      (wAxisValue (wNatPosition L) a b tag i j=0 ∧ Γ<wAxisDiff (wNatPosition L) (wNatVector U) a b tag i j)) :
    0<wAxisValue (wNatPosition X) a b tag i j := by
  let k := tag/2%3
  have hv (Y : Nat → Triangle Rat) : wAxisValue (wNatPosition Y) a b tag i j=
      wSignedArea Y a b (wFiniteCorner i) (wFiniteCorner j) (wFiniteCorner k) (wFiniteCorner ((k+1)%3))
        (decide (tag/6≠0)) (decide (tag%2≠0)) := by
    by_cases hf : tag/6=0 <;> by_cases hs : tag%2=0 <;>
      simp [wAxisValue,wSignedArea,wNatPosition,hf,hs,k,pdet,det]
  have hd : wAxisDiff (wNatPosition L) (wNatVector U) a b tag i j=
      wSignedDiff L U a b (wFiniteCorner i) (wFiniteCorner j) (wFiniteCorner k) (wFiniteCorner ((k+1)%3))
        (decide (tag/6≠0)) (decide (tag%2≠0)) := by
    by_cases hf : tag/6=0 <;> by_cases hs : tag%2=0 <;>
      simp [wAxisDiff,wSignedDiff,wNatPosition,wNatVector,hf,hs,k,compRow,pdet,det]
  rw [hv]
  rw [hv,hd] at h
  exact w_cort_signed n X L U C Γ hc a b ha hb _ _ _ _ _ _ h

theorem w_layout_raw_positions (fc : Nat → Tri3) (g k : Nat) (hk : k<3) :
    cpt fc g k=smul (denB:Rat) (wNatPosition (wPhysicalTriangle fc) g k) := by
  let j : Fin 3 := ⟨k,hk⟩
  simpa only [wNatPosition,show wFiniteCorner k=j from w_finite_corner j] using w_raw_corner fc g j

theorem w_layout_raw_fields (x : W) (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o)
    (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (g k : Nat) (hk : k<3) :
    wSelectedField d L U g k=smul (1/(denB:Rat)) (wNatVector (wPhysicalField d L U) g k) := by
  let j : Fin 3 := ⟨k,hk⟩
  simpa only [wNatVector,show wFiniteCorner k=j from w_finite_corner j] using w_physical_field x o d L U g j

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_area_scale
#print axioms ConvexUnfolding.SectionJ.Canonical.w_diff_scale
#print axioms ConvexUnfolding.SectionJ.Canonical.w_cort_axis
