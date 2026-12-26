module

public import ConvexUnfolding.Nets.TheoremT.RBits

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Sharper planar (R-bits) for hinge lengths: `|u|² ≥ 2^-(4 Cp)`

Module `ConvexUnfolding.Nets.TheoremT.SharpBits`, namespace `ConvexUnfolding.SectionI.TheoremT`.

**What is proved.**
* `sub_sq_gap`: for two rationals of at most `C` bits (`Con.ratBits`), `x1 ≠ x0` implies
  `2^-(4C) ≤ (x1−x0)²` (the difference has denominator at most `2^(2C)`).
* `sq2_gap4`: a positive squared edge length `(x1−x0)² + (y1−y0)²` of two points with `C`-bit coordinates is
  `≥ 2^-(4C)`. This replaces `ConvexUnfolding.Nets.TheoremT.RBits.sq2_gap` (`2^-(8C)`, integrality of the whole sum) by the
  coordinatewise bound FHT's (R-bits) uses ("two distinct footprint points are at distance at least
  `2^(-2 C_p)`").
* **`facet_rbits4`**: for every facet `f ∈ o.facets` of `Con.reference H x` with positively oriented
  reference footprint, `2^-(4 Cp) ≤ sq (faceU (f.value 0))`.

**Why it matters.** The binding schedule row `hrow2` of `corT_con_body2` needs
`log2 (10·g3·(K2+1)) ≤ ell = 100 + 4 LF + 10 db` with only `db ≥ 3 Cp` guaranteed. `g3` has the term
`(1/Dmin)³ (1/Smin)` and `K2` the factor `(1/Smin)²`; with `Smin = 2^-(8Cp)` the `Cp`-degree is `46 > 30`,
with `Smin = 2^-(4Cp)` it is `18 + 4 + 8 = 30 ≤ 30` (see `ConvexUnfolding.Nets.TheoremT.Row2`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open ConvexUnfolding.PlaneRigidity ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionI.PropW

/-- Ring identity: a squared difference times the squared two denominators. -/
theorem sub_sq_scaled (x0 x1 d0 d1 : Rat) :
    ((x1-x0)*(x1-x0))*((d0*d1)*(d0*d1))=((x1*d1)*d0-(x0*d0)*d1)*((x1*d1)*d0-(x0*d0)*d1) := by
  grind

/-- **Coordinatewise (R-bits).** A nonzero difference of two `C`-bit rationals has square `≥ 2^-(4C)`. -/
theorem sub_sq_gap (x0 x1 : Rat) (C : Nat) (hx0 : Con.ratBits x0 ≤ C) (hx1 : Con.ratBits x1 ≤ C)
    (hne : x1 ≠ x0) : 1/power (4*C) ≤ (x1-x0)*(x1-x0) := by
  have hd0 := den_pos_rat x0; have hd1 := den_pos_rat x1
  have hM0 : (0:Rat)<(x0.den : Rat)*(x1.den : Rat) := Rat.mul_pos hd0 hd1
  have hpos : 0<(x1-x0)*(x1-x0) := by
    have q := square_nonnegative (x1-x0)
    have hz : (x1-x0)*(x1-x0) ≠ 0 := by
      intro h
      rcases Rat.mul_eq_zero.mp h with h | h <;> exact hne (by grind)
    grind
  apply pos_int_gap _ (((x0.den : Rat)*(x1.den : Rat))*((x0.den : Rat)*(x1.den : Rat))) _ hpos (Rat.mul_pos hM0 hM0)
  · have pc := Rat.le_of_lt (power_pos C)
    have a0 := nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hx0)
    have a1 := nat_lt_power _ _ (Val.den_lt_of_ratBits _ _ hx1)
    have p1 : (x0.den : Rat)*(x1.den : Rat) ≤ power C*power C :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hd0)) (Rat.mul_le_mul_of_nonneg_right a0 pc)
    have pcc := Rat.mul_nonneg pc pc
    have p2 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left p1 (Rat.le_of_lt hM0))
      (Rat.mul_le_mul_of_nonneg_right p1 pcc)
    rw [show 4*C=C+C+C+C by omega]
    simp only [power_add]
    grind
  · rw [sub_sq_scaled]
    have I := fun (q : Rat) => isIntQ_num q
    have N := fun (n : Nat) => isIntQ_nat n
    repeat' first
      | exact I _ | exact N _
      | apply isIntQ_add | apply isIntQ_sub | apply isIntQ_mul

/-- **Planar (R-bits), squared edge length, sharp form** `2^-(4C)`. -/
theorem sq2_gap4 (x0 x1 y0 y1 : Rat) (C : Nat) (hx0 : Con.ratBits x0 ≤ C) (hx1 : Con.ratBits x1 ≤ C)
    (hy0 : Con.ratBits y0 ≤ C) (hy1 : Con.ratBits y1 ≤ C)
    (hpos : 0<(x1-x0)*(x1-x0)+(y1-y0)*(y1-y0)) :
    1/power (4*C) ≤ (x1-x0)*(x1-x0)+(y1-y0)*(y1-y0) := by
  have qx := square_nonnegative (x1-x0)
  have qy := square_nonnegative (y1-y0)
  by_cases hx : x1=x0
  · have hy : y1 ≠ y0 := by
      intro hy; subst hx; subst hy; grind
    have := sub_sq_gap y0 y1 C hy0 hy1 hy
    grind
  · have := sub_sq_gap x0 x1 C hx0 hx1 hx
    grind

/-- **(R-bits) for the hinge vectors of CON's facets, sharp form**: `2^-(4 Cp) ≤ |u|²`. -/
theorem facet_rbits4 (H : Interface.W → Nat) (x : Interface.W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output) (hr : Con.reference H x=some o)
    (f : LiteralStellarBirth.EFacet) (hf : f∈o.facets) (hpos : 0<det (faceU (f.value 0)) (faceV (f.value 0))) :
    1/power (4*Con.Cp o) ≤ sq (faceU (f.value 0)) := by
  have h8 := (facet_rbits H x src hx o hr f hf hpos).2
  have hq : 0<1/power (8*Con.Cp o) := by
    rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_pos.mpr (power_pos _)
  obtain ⟨a, b, _, ha, hb, _, e0, e1, _⟩ := facet_corners_ref H x src hx o hr f hf
  obtain ⟨ax, ay⟩ := refPoint_xy_bits o a ha
  obtain ⟨bx, by'⟩ := refPoint_xy_bits o b hb
  have hs : sq (faceU (f.value 0))=
      ((Con.refPoint o b).x-(Con.refPoint o a).x)*((Con.refPoint o b).x-(Con.refPoint o a).x)+
      ((Con.refPoint o b).y-(Con.refPoint o a).y)*((Con.refPoint o b).y-(Con.refPoint o a).y) := by
    unfold sq dot faceU; rw [e0, e1]
  rw [hs] at h8 ⊢
  exact sq2_gap4 _ _ _ _ _ ax bx ay by' (by grind)

end ConvexUnfolding.SectionI.TheoremT
