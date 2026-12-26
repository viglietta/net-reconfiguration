module
public import ConvexUnfolding.Nets.TheoremT.ExteriorGridBasis
public import ConvexUnfolding.Polyhedron.Source.SourcePlacement
public import ConvexUnfolding.Polyhedron.Source.SourcePrecisionBudget

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A common area unit for arbitrary source counts and the six exterior reflections

Multiplying the exterior denominator by 3125 clears the denominators of
both the source center and its unit displacement. The remaining scale
is exactly the integer product of the compression power, count and target.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorGrid
open Lean.Grind Std
open ConvexUnfolding.SectionC.SourcePlacement ConvexUnfolding.SectionC.DyadicBounds

def baseDen : Rat := 3125*latticeDen
def factor (N T L : Nat) : Nat := 2^L*N*T
def combinedDen (N T L : Nat) : Rat := baseDen*(factor N T L : Rat)

theorem base_pos : 0<baseDen := by decide +kernel
theorem base_bound : baseDen≤power 917 := by decide +kernel

theorem grid_scale {D : Rat} {p : Rat × Rat} (n : Nat) (h : Grid D p) : Grid (D*(n:Rat)) p := by
  obtain ⟨a,b,ha,hb⟩ := h
  refine ⟨a*n,b*n,?_,?_⟩ <;> simp only [Rat.intCast_mul,Rat.intCast_natCast] <;> grind

theorem exterior_combined {p : Rat × Rat} (h : Grid latticeDen p) (N T L : Nat) :
    Grid (combinedDen N T L) p := by
  apply grid_scale
  have hb := grid_scale 3125 h
  simpa only [baseDen,Rat.natCast_ofNat,Rat.mul_comm latticeDen] using hb

theorem source_den_constants :
    checkedGrid baseDen (1/2,centerY)=true ∧ checkedGrid baseDen (0,centerY/1000000)=true := by
  decide +kernel

theorem factor_eq (N T L : Nat) : (factor N T L : Rat)=power L*(N:Rat)*(T:Rat) := by
  simp only [factor,power,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]

theorem factor_pos {N T : Nat} (hn : 0<N) (ht : 0<T) (L : Nat) : 0<(factor N T L : Rat) := by
  rw [factor_eq]
  exact Rat.mul_pos (Rat.mul_pos (power_pos _) (Rat.natCast_pos.mpr hn)) (Rat.natCast_pos.mpr ht)

theorem source_combined (N T L i : Nat) (hn : 0<N) (ht : 0<T) :
    Grid (combinedDen N T L) ((1:Rat)/2,literalSourceY N T L i) := by
  obtain ⟨a,b,h1,h2⟩ := checked_grid _ _ source_den_constants.1
  obtain ⟨_,c,_,h3⟩ := checked_grid _ _ source_den_constants.2
  let F := factor N T L
  have hF : (F:Rat)=power L*(N:Rat)*(T:Rat) := factor_eq _ _ _
  have hN := Rat.natCast_pos.mpr hn
  have hT := Rat.natCast_pos.mpr ht
  have hp := power_pos L
  have hd : 0<(1000000:Rat)*(T:Rat)*power L := Rat.mul_pos (Rat.mul_pos (by decide) hT) hp
  have hc := Rat.mul_inv_cancel _ (Rat.ne_of_gt hd)
  have hni := Rat.mul_inv_cancel _ (Rat.ne_of_gt hN)
  have he : (F:Rat)*epsilon T L*((i:Rat)/(N:Rat))=(i:Rat)/1000000 := by
    change (F:Rat)*(1/(1000000*(T:Rat)*power L))*((i:Rat)/(N:Rat))=_
    simp only [Rat.div_def,Rat.one_mul]
    calc
      _ = (i:Rat)/1000000*((1000000*(T:Rat)*power L)*(1000000*(T:Rat)*power L)⁻¹)*
          ((N:Rat)*(N:Rat)⁻¹) := by rw [hF]; grind
      _ = _ := by rw [hc,hni]; grind
  change baseDen*(1/2:Rat)=(a:Rat) at h1
  change baseDen*centerY=(b:Rat) at h2
  change baseDen*(centerY/1000000)=(c:Rat) at h3
  refine ⟨a*F,b*F-c*i,?_,?_⟩
  · simp only [combinedDen,F,Rat.intCast_mul,Rat.intCast_natCast]
    grind
  · simp only [combinedDen,literalSourceY_eq,sourceY,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast]
    change baseDen*(F:Rat)*(centerY*(1-epsilon T L*((i:Rat)/(N:Rat))))=_
    calc
      _ = baseDen*centerY*(F:Rat)-baseDen*centerY*((F:Rat)*epsilon T L*((i:Rat)/(N:Rat))) := by grind
      _ = _ := by rw [he,←h2,←h3]; simp only [Rat.div_def]; grind

theorem combined_area_bound (N T L : Nat) (hn : 0<N) (ht : 0<T) :
    combinedDen N T L*combinedDen N T L ≤ power (1834+2*L)*(((N:Rat)*(N:Rat))*((T:Rat)*(T:Rat))) := by
  have hD := base_bound
  have hd := base_pos
  have hf := Rat.le_of_lt (factor_pos hn ht L)
  have hsq := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right hD (Rat.le_of_lt hd)) (Rat.mul_nonneg hf hf)
  have hsq' := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left hD (power_nonneg 917)) (Rat.mul_nonneg hf hf)
  have h := Rat.le_trans hsq hsq'
  rw [factor_eq] at h
  change (baseDen*(factor N T L : Rat))*(baseDen*(factor N T L : Rat))≤_
  rw [factor_eq,show 1834+2*L=917+917+(L+L) by omega,power_add,power_add 917,power_add L]
  grind

#print axioms source_combined
#print axioms combined_area_bound
end ConvexUnfolding.SectionK.ExteriorGrid
