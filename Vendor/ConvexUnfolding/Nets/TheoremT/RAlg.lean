module

public import ConvexUnfolding.Nets.TheoremT.RBits
public import ConvexUnfolding.Nets.TheoremT.ConInst

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Layout constants of Theorem T as algebra in `P`, `1/Smin`, `1/Dmin` (R-grad replaced by algebra)

Module `ConvexUnfolding.Nets.TheoremT.RAlg`, namespace `ConvexUnfolding.SectionI.TheoremT`.

For a face with footprint edges `u`, `v` and height differences `e`, `f`, all bounded by `P` (`n1 u, n1 v ≤ P`,
`|e|, |f| ≤ P`), with `Smin ≤ |u|²` and `Dmin ≤ det(u, v)`:

* `n1_zOf_le`: `n1 (zOf u v) ≤ 2P²/Smin`;  `n1_cornerZ_le`: `n1 (cornerZ z k) ≤ 1 + n1 z` (so `Zc := ZcC P Smin`);
* `wf_cinv_le`: if `u_i = w·u_p` (complex product; this is W's `hinge_recurrence`), `n1 u_i, n1 u_p ≤ P` and
  `Smin ≤ |u_i|²`, then `|w|² ≠ 0` and `n1 (cinv w) ≤ WiC P Smin = 2P²/Smin`.

Pure algebra; no data, no `decide`.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.TheoremT

open ConvexUnfolding.PlaneRigidity ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionC.DyadicBounds
  ConvexUnfolding.SectionI.PropW

/-- Bound for `n1 (cinv (edge factor))`. -/
def WiC (P Smin : Rat) : Rat := 2*(P*P)/Smin
/-- Bound for `n1 (cornerZ z k)`. -/
def ZcC (P Smin : Rat) : Rat := 1+2*(P*P)/Smin
/-- Bound for `n1 (etaOf u v e f)`. -/
def HetaC (P Smin Dmin : Rat) : Rat :=
  2*(P*P*(P*P))/(Smin*Smin)+(4*(P*P*(P*P))/(2*Dmin)*(P*P)+P*P*(P*P))/(Smin*Smin)

theorem abs_div_le_of (a s M Smin : Rat) (ha : a.abs ≤ M) (hS0 : 0<Smin) (hS : Smin ≤ s) :
    (a/s).abs ≤ M/Smin := by
  have hs0 : 0<s := by grind
  have hi : s*s⁻¹=1 := Rat.mul_inv_cancel s (by grind)
  have hI : Smin*Smin⁻¹=1 := Rat.mul_inv_cancel Smin (by grind)
  have hip : 0<s⁻¹ := Rat.inv_pos.mpr hs0
  have hle : s⁻¹ ≤ Smin⁻¹ := inv_le_inv' Smin s Smin⁻¹ s⁻¹ hS0 hS hI hi
  rw [Rat.div_def, Rat.div_def]
  have h1 := abs_mul_le a s⁻¹
  have h2 : (s⁻¹).abs=s⁻¹ := Rat.abs_of_nonneg (Rat.le_of_lt hip)
  rw [h2] at h1
  have hM0 : 0 ≤ M := Rat.le_trans (abs_nonneg' a) ha
  have m1 := Rat.mul_le_mul_of_nonneg_right ha (Rat.le_of_lt hip)
  have m2 := Rat.mul_le_mul_of_nonneg_left hle hM0
  exact Rat.le_trans h1 (Rat.le_trans m1 m2)

theorem sq_le_P (u : Point Rat) (P : Rat) (hu : n1 u ≤ P) : sq u ≤ P*P := by
  have h := psq_le u
  have h0 := n1_nonneg u
  have := PropW.mul_le_mul4 _ _ _ _ h0 hu h0 hu
  exact Rat.le_trans h this

/-- `n1 (zOf u v) ≤ 2P²/Smin`. -/
theorem n1_zOf_le (u v : Point Rat) (P Smin : Rat) (hu : n1 u ≤ P) (hv : n1 v ≤ P) (hS0 : 0<Smin)
    (hS : Smin ≤ sq u) : n1 (zOf u v) ≤ 2*(P*P)/Smin := by
  have h1 := abs_div_le_of (dot u v) (sq u) (P*P) Smin (abs_pdot_le_of u v P P hu hv) hS0 hS
  have h2 := abs_div_le_of (det u v) (sq u) (P*P) Smin
    (Rat.le_trans (det_abs_le u v) (PropW.mul_le_mul4 _ _ _ _ (n1_nonneg u) hu (n1_nonneg v) hv)) hS0 hS
  have e : n1 (zOf u v)=(dot u v/sq u).abs+(det u v/sq u).abs := rfl
  rw [e]
  have e2 : 2*(P*P)/Smin=(P*P)/Smin+(P*P)/Smin := by rw [Rat.div_def, Rat.div_def]; grind
  rw [e2]
  grind

theorem n1_cornerZ_le (z : Point Rat) (k : Fin 3) : n1 (cornerZ z k) ≤ 1+n1 z := by
  have h0 := n1_nonneg z
  unfold cornerZ
  split
  · show n1 ((0:Rat),(0:Rat)) ≤ _; rw [n1_zero]; grind
  · split
    · show (1:Rat).abs+(0:Rat).abs ≤ _; rw [Rat.abs_of_nonneg (by decide), Rat.abs_of_nonneg (by decide)]; grind
    · grind

/-- `n1 (cornerZ (zOf u v) k) ≤ ZcC P Smin`. -/
theorem n1_cornerZ_zOf_le (u v : Point Rat) (P Smin : Rat) (hu : n1 u ≤ P) (hv : n1 v ≤ P) (hS0 : 0<Smin)
    (hS : Smin ≤ sq u) (k : Fin 3) : n1 (cornerZ (zOf u v) k) ≤ ZcC P Smin := by
  have := n1_zOf_le u v P Smin hu hv hS0 hS
  have := n1_cornerZ_le (zOf u v) k
  unfold ZcC; grind

/-- `n1 (etaOf u v e f) ≤ HetaC P Smin Dmin`. -/
theorem n1_etaOf_le (u v : Point Rat) (e f P Smin Dmin : Rat) (hu : n1 u ≤ P) (hv : n1 v ≤ P)
    (he : e.abs ≤ P) (hf : f.abs ≤ P) (hS0 : 0<Smin) (hS : Smin ≤ sq u) (hD0 : 0<Dmin) (hD : Dmin ≤ det u v) :
    n1 (etaOf u v e f) ≤ HetaC P Smin Dmin := by
  have hP0 : 0 ≤ P := Rat.le_trans (n1_nonneg u) hu
  have PP0 : 0 ≤ P*P := Rat.mul_nonneg hP0 hP0
  have hsu := sq_le_P u P hu
  have hsv := sq_le_P v P hv
  have hsu0 := sq_nonneg' u
  have hsv0 := sq_nonneg' v
  have adot : (dot u v).abs ≤ P*P := abs_pdot_le_of u v P P hu hv
  have adet := Rat.le_trans (det_abs_le u v) (PropW.mul_le_mul4 _ _ _ _ (n1_nonneg u) hu (n1_nonneg v) hv)
  have aef := abs_mul_le_of e f P P he hf
  have aee := abs_mul_le_of e e P P he he
  have aff := abs_mul_le_of f f P P hf hf
  have asu : (sq u).abs ≤ P*P := by rw [Rat.abs_of_nonneg hsu0]; exact hsu
  have asv : (sq v).abs ≤ P*P := by rw [Rat.abs_of_nonneg hsv0]; exact hsv
  have hSS0 : 0<Smin*Smin := Rat.mul_pos hS0 hS0
  have hSS : Smin*Smin ≤ sq u*sq u := PropW.mul_le_mul4 _ _ _ _ (Rat.le_of_lt hS0) hS (Rat.le_of_lt hS0) hS
  -- first component
  have n1c : ((e*f)*sq u-dot u v*(e*e)).abs ≤ 2*(P*P*(P*P)) := by
    have a := abs_mul_le_of _ _ _ _ aef asu
    have b := abs_mul_le_of _ _ _ _ adot aee
    have := abs_sub_le ((e*f)*sq u) (dot u v*(e*e))
    grind
  have c1 := abs_div_le_of _ _ _ _ n1c hSS0 hSS
  -- d1Of
  have nd : (sq u*(f*f)+(e*e)*sq v-2*dot u v*(e*f)).abs ≤ 4*(P*P*(P*P)) := by
    have a := abs_mul_le_of _ _ _ _ asu aff
    have b := abs_mul_le_of _ _ _ _ aee asv
    have c := abs_mul_le_of _ _ _ _ adot aef
    have e2 : 2*dot u v*(e*f)=2*(dot u v*(e*f)) := by grind
    have c' : (2*(dot u v*(e*f))).abs ≤ 2*((P*P)*(P*P)) := by
      have := abs_mul_le (2:Rat) (dot u v*(e*f))
      rw [Rat.abs_of_nonneg (show (0:Rat) ≤ 2 by decide)] at this
      grind
    rw [e2]
    have := abs_sub_le (sq u*(f*f)+(e*e)*sq v) (2*(dot u v*(e*f)))
    have := abs_add_le (sq u*(f*f)) ((e*e)*sq v)
    grind
  have hd2 : 2*Dmin ≤ 2*det u v := by grind
  have d1b := abs_div_le_of _ _ _ _ nd (show 0<2*Dmin by grind) hd2
  have d1e : d1Of u v e f=(sq u*(f*f)+(e*e)*sq v-2*dot u v*(e*f))/(2*det u v) := rfl
  rw [← d1e] at d1b
  have n2c : (d1Of u v e f*sq u-det u v*(e*e)).abs ≤ 4*(P*P*(P*P))/(2*Dmin)*(P*P)+P*P*(P*P) := by
    have a := abs_mul_le_of _ _ _ _ d1b asu
    have b := abs_mul_le_of _ _ _ _ adet aee
    have := abs_sub_le (d1Of u v e f*sq u) (det u v*(e*e))
    grind
  have c2 := abs_div_le_of _ _ _ _ n2c hSS0 hSS
  have ee : n1 (etaOf u v e f)=(((e*f)*sq u-dot u v*(e*e))/(sq u*sq u)).abs+
      ((d1Of u v e f*sq u-det u v*(e*e))/(sq u*sq u)).abs := rfl
  rw [ee]
  unfold HetaC
  grind

theorem cinv_eq (w : Point Rat) : TheoremT.cinv w=PropW.cinv w := rfl

/-- **Edge-factor bound (R-bits form).** -/
theorem wf_cinv_le (w ui up : Point Rat) (P Smin : Rat) (h : ui=cmul w up) (hui : n1 ui ≤ P) (hup : n1 up ≤ P)
    (hS0 : 0<Smin) (hS : Smin ≤ sq ui) : sq w≠0 ∧ n1 (TheoremT.cinv w) ≤ WiC P Smin := by
  have hsq := sq_cmul w up
  rw [← h] at hsq
  have hsu := sq_le_P up P hup
  have hsi := sq_le_P ui P hui
  have hsw0 := sq_nonneg' w
  have hsp0 := sq_nonneg' up
  have hw : 0<sq w := by
    apply Classical.byContradiction
    intro hc
    have : sq w=0 := by grind
    rw [this] at hsq; grind
  refine ⟨by grind, ?_⟩
  rw [cinv_eq, n1_cinv w hw]
  generalize hx : n1 w*(1/psq w)=X
  have hX0 : 0 ≤ X := by
    rw [← hx]; exact Rat.mul_nonneg (n1_nonneg w) (by rw [Rat.div_def, Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr hw))
  have hn := n1_sq_le w
  have hpw : psq w=sq w := rfl
  rw [hpw] at hx
  have hinv : sq w*(1/sq w)=1 := by rw [Rat.div_def, Rat.one_mul]; exact Rat.mul_inv_cancel _ (by grind)
  -- X·X·s ≤ 2
  have hXs : X*sq w=n1 w := by rw [← hx]; grind
  have hXX : X*X*sq w*sq w ≤ 2*sq w := by
    have : X*X*sq w*sq w=(X*sq w)*(X*sq w) := by grind
    rw [this, hXs]; exact hn
  have hXX2 : X*X*sq w ≤ 2 := by
    apply Classical.byContradiction
    intro hc
    have := Rat.mul_lt_mul_of_pos_right (show 2<X*X*sq w by grind) hw
    grind
  -- c = 2P²/Smin, c·Smin = 2P²
  have hc : WiC P Smin*Smin=2*(P*P) := by
    unfold WiC; rw [Rat.div_def]
    have := Rat.mul_inv_cancel Smin (by grind); grind
  have hP2 : Smin ≤ P*P := Rat.le_trans hS hsi
  have hc1 : 1 ≤ WiC P Smin := by
    apply Classical.byContradiction
    intro hn1
    have := Rat.mul_lt_mul_of_pos_right (show WiC P Smin<1 by grind) hS0
    grind
  -- X·X ≤ c
  have hXXc : X*X ≤ WiC P Smin := by
    apply Classical.byContradiction
    intro hn1
    have a1 := Rat.mul_lt_mul_of_pos_right (show WiC P Smin<X*X by grind) hS0
    -- X·X·Smin ≤ X·X·(s·|up|²) ≤ X·X·s·P² ≤ 2P²
    have hXX0 : 0 ≤ X*X := Rat.mul_nonneg hX0 hX0
    have a2 := Rat.mul_le_mul_of_nonneg_left hS hXX0
    rw [hsq] at a2
    have a3 := Rat.mul_le_mul_of_nonneg_left hsu (Rat.mul_nonneg hXX0 hsw0)
    have a4 := Rat.mul_le_mul_of_nonneg_right hXX2 (Rat.le_trans hsp0 hsu)
    have e1 : X*X*(sq w*sq up)=X*X*sq w*sq up := by grind
    grind
  apply Classical.byContradiction
  intro hn1
  have a1 := Rat.mul_lt_mul_of_pos_right (show WiC P Smin<X by grind) (show 0<X by grind)
  have a2 := Rat.mul_le_mul_of_nonneg_left (show 1 ≤ X by grind) (show 0 ≤ WiC P Smin by grind)
  grind

end ConvexUnfolding.SectionI.TheoremT
