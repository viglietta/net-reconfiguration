import Bridge.ChainScore

namespace Bridge.Chain.Cuts
open ConvexUnfolding TriangleSemantics PlaneRigidity RationalTreeDevelopment
open SectionI SectionI.TheoremT SectionI.Fib SectionI.Fib.CT SectionI.Fib.CP
open SectionC.DyadicBounds SingleCut
noncomputable section

def fractionBits (n f : Nat) := 2*n+600+17+f
def fraction (n f : Nat) := radius (fractionBits n f)

theorem fraction_spec {ι : Type} {d : Problem ι} (two : 2 ≤ d.labels.length) (f : Nat) :
    let lam := fraction (Padded.count d) f
    0 < lam ∧ lam ≤ 1/2 ∧ lam * (1536 * power f) ≤ unit d / 64 := by
  intro lam
  have small : lam ≤ 1/2 := Rat.le_trans
    (radius_mono 1 _ (by unfold fractionBits; omega)) (by decide +kernel)
  have t : lam * power f = radius (2*Padded.count d+600)*radius 17 := by
    unfold lam fraction fractionBits
    rw [radius_plus _ f,Rat.mul_assoc,radius_power,Rat.mul_one,radius_plus]
  rw [show radius 17 = 1 / 131072 by decide +kernel] at t
  have lo := unit_lower two
  have pos := unit_pos d
  exact ⟨radius_pos _,small,by grind⟩

def area (T : Triangle Rat) (s : P3) :=
  orient (corner T s.1) (corner T s.2.1) (corner T s.2.2)

theorem area_developed {F : Nat} {X Lay : Nat → Triangle Rat} {V : Nat → Fin 3 → Point Rat}
    {c B : Rat} (bound : CornerBounds.Bounds F X Lay V c (c*c*B) B B)
    (small : c ≤ 1) {i : Nat} (hi : i < F) {s : P3} (hs : Perm3 s)
    (h : CornerBounds.loss c B < area (Lay i) s) : 0 < area (X i) s := by
  obtain ⟨a,b,d⟩ := admW_e 4 (by decide +kernel)
  have eq (Y : Nat → Triangle Rat) :
      Dval Y i i (place s H2W.e0) (place s H2W.e1) (place s H2W.e2) = area (Y i) s := by
    rw [H2W.dval_orient,← carry_pt _ _ hs,← carry_pt _ _ hs,← carry_pt _ _ hs,
      H2W.carry_e0,H2W.carry_e1,H2W.carry_e2]
    rfl
  rw [← eq] at h ⊢
  exact (CornerBounds.uniform bound small).1 i i _ _ _ hi hi
    (admW_place _ _ _ hs a) (admW_place _ _ _ hs b) (admW_place _ _ _ hs d) h

theorem sides (Lay : Nat → Triangle Rat) (i j : Nat) (s t : P3) (hs : Perm3 s) (ht : Perm3 t)
    (left : corner (Lay i) s.1 = corner (Lay j) t.2.1)
    (right : corner (Lay i) s.2.1 = corner (Lay j) t.1)
    {a b C : Rat} (one : a+b = 1) (ha : C < a * area (Lay i) s) (hb : C < b * area (Lay i) s) :
    C < Dval Lay i j (place s H2W.e1) (place s H2W.e2) (place t (b,a,0)) ∧
    C < Dval Lay i j (place s H2W.e2) (place s H2W.e0) (place t (b,a,0)) := by
  have same : carry (CP.pt (Lay j) t) (b,a,0) = carry (CP.pt (Lay i) s) (a,b,0) := by
    apply Prod.ext <;> simp only [carry,combination,CP.pt,left,right] <;> grind only
  simp only [H2W.dval_orient,← carry_pt _ _ hs,← carry_pt _ _ ht,same,
    H2W.carry_e0,H2W.carry_e1,H2W.carry_e2,H2W.orient_point_bc _ _ _ one,
    H2W.orient_point_ca _ _ _ one]
  exact ⟨ha,hb⟩

theorem area_gap {C : Rat} {i a : Nat}
    (small : C < radius (i+a)) (tiny : radius i ≤ 1/2)
    {A : Rat} (big : radius a ≤ A) :
    C < A ∧ C < radius i * A ∧ C < (1-radius i)*A := by
  have pos := radius_pos a
  have prod := Rat.mul_le_mul_of_nonneg_left big (radius_nonneg i)
  have add := Rat.mul_le_mul_of_nonneg_right tiny (show 0 ≤ A by grind only)
  rw [radius_plus] at small
  grind

end
end Bridge.Chain.Cuts
