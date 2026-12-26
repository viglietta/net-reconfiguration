module

public import ConvexUnfolding.Nets.Strong.FanCert

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The algebraic replacement of Lemma F: a gap direction separates every non-consecutive fan pair

Module `ConvexUnfolding.Nets.Strong.FanOrder`,
namespace `ConvexUnfolding.SectionI.Strong.FanOrder`.

No angle and no square root is used. Proved:

* the **half-plane angular order** `lt` on nonzero plane vectors, read from the reference direction
  `(1,0)`: `up P` (polar angle in `[0, π)`), and `lt P Q` iff `P` is up and `Q` is not, or both
  lie in the same half and `cr P Q > 0`;
* `lt_trans` (transitivity) and `lt_split` (negative transitivity: `lt x z → lt x y ∨ lt y z`)
  for nonzero vectors, from the Plücker identity `y₂·cr(x,z) = z₂·cr(x,y) + x₂·cr(y,z)` and the
  symmetry `P ↦ -P` exchanging the two halves;
* `lt_step`: a counterclockwise sector (`cr a b > 0`) whose closed cone misses the reference
  direction (`a₂ > 0 ∨ b₂ < 0`) has `lt a b`; `sector_lo`, `sector_hi`: every nonzero vector of
  that closed cone is neither before `a` nor after `b`;
* `rot d v = (dot(d,v), cr(d,v))`: `cr (rot d u) (rot d v) = |d|²·cr u v`, so any nonzero gap
  direction `d` can be rotated to `(1,0)`;
* **`fan_cone_disjoint`**: rays `r 0, …, r k` with `cr (r (i-1)) (r i) > 0` and a gap
  direction `d ≠ 0` lying in no closed sector (`¬(cr (r (i-1)) d ≥ 0 ∧ cr d (r i) ≥ 0)`):
  for `i + 2 ≤ j`, the closed cones of sectors `i` and `j` meet only at `0`;
* **`fan_contact`**: the developed fan `o; A 0, …, A k` with counterclockwise faces
  `(o, A (i-1), A i)` and a gap point `G ≠ o` with `¬(0 ≤ orient o (A (i-1)) G ∧ 0 ≤ orient o G (A i))`
  for every `i`: every non-consecutive pair of fan faces is `ContactGlued` with any mask marking the
  apex (closed contact only at `o`).

So, for one wedge, the per-pair sign data of `FanCert.glueCert_fan` is replaced by the face
orientations (which every development has) and `2k` signs of one gap direction.

-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Strong.FanOrder

open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.Strong.ClosedContact (ContactGlued InHull pick)

/-- Cross product of plane vectors. -/
def cr (u v : Rat × Rat) : Rat := u.1*v.2-u.2*v.1

theorem tri (a b : Rat) : a<b ∨ a=b ∨ b<a := by
  rcases Rat.le_total (a:=a) (b:=b) with h|h
  · rcases Rat.le_iff_lt_or_eq.mp h with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases Rat.le_iff_lt_or_eq.mp h with h|h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h.symm)

/-- Polar angle in `[0, π)` relative to `(1,0)`. -/
def up (P : Rat × Rat) : Prop := 0<P.2 ∨ (P.2=0 ∧ 0<P.1)

/-- Nonzero vector. -/
def NZ (P : Rat × Rat) : Prop := P.1≠0 ∨ P.2≠0

/-- The half-plane angular order from `(1,0)`. -/
def lt (P Q : Rat × Rat) : Prop := (up P ∧ ¬ up Q) ∨ ((up P ↔ up Q) ∧ 0<cr P Q)

theorem not_up (P : Rat × Rat) (hP : NZ P) (h : ¬ up P) : P.2<0 ∨ (P.2=0 ∧ P.1<0) := by
  unfold up at h
  unfold NZ at hP
  by_cases h2 : P.2<0
  · exact Or.inl h2
  · right
    have h2' : P.2=0 := by
      rcases tri P.2 0 with e|e|e
      · exact absurd e h2
      · exact e
      · exact absurd (Or.inl e) h
    refine ⟨h2', ?_⟩
    rcases tri P.1 0 with h1|h1|h1
    · exact h1
    · rcases hP with hP|hP
      · exact absurd h1 hP
      · exact absurd h2' hP
    · exact absurd (Or.inr ⟨h2', h1⟩) h

theorem up_nonneg (P : Rat × Rat) (h : up P) : 0≤P.2 := by
  rcases h with h|⟨h, _⟩
  · exact Rat.le_of_lt h
  · rw [h]; exact Rat.le_refl

/-- The Plücker identity for the reference direction `(1,0)`. -/
theorem plucker (u v w : Rat × Rat) : v.2*cr u w=w.2*cr u v+u.2*cr v w := by
  unfold cr; grind

/-- Same half (up), transitivity. -/
theorem up_trans (u v w : Rat × Rat) (hu : up u) (hv : up v) (hw : up w)
    (h1 : 0<cr u v) (h2 : 0<cr v w) : 0<cr u w := by
  have hu2 := up_nonneg u hu
  have hp := plucker u v w
  rcases hv with hv|⟨hv0, hv1⟩
  · rcases hw with hw|⟨hw0, hw1⟩
    · have a1 := Rat.mul_pos hw h1
      have a2 := Rat.mul_nonneg hu2 (Rat.le_of_lt h2)
      have : 0<v.2*cr u w := by rw [hp]; grind
      exact (Rat.mul_pos_iff_of_pos_left hv).mp this
    · exfalso
      unfold cr at h2
      rw [hw0] at h2
      have := Rat.mul_pos hv hw1
      grind
  · exfalso
    unfold cr at h1
    rw [hv0] at h1
    have := Rat.mul_nonneg hu2 (Rat.le_of_lt hv1)
    grind

/-- Same half (up), negative transitivity. -/
theorem up_split (x y z : Rat × Rat) (hx : up x) (hy : up y) (hz : up z)
    (h : 0<cr x z) : 0<cr x y ∨ 0<cr y z := by
  have hx2 := up_nonneg x hx
  have hz2 := up_nonneg z hz
  have hp := plucker x y z
  rcases hy with hy|⟨hy0, hy1⟩
  · have l := Rat.mul_pos hy h
    by_cases c1 : 0<cr x y
    · exact Or.inl c1
    · by_cases c2 : 0<cr y z
      · exact Or.inr c2
      · exfalso
        have c1' : 0≤-cr x y := by
          rcases tri (cr x y) 0 with e|e|e
          · grind
          · grind
          · exact absurd e c1
        have c2' : 0≤-cr y z := by
          rcases tri (cr y z) 0 with e|e|e
          · grind
          · grind
          · exact absurd e c2
        have m1 := Rat.mul_nonneg hz2 c1'
        have m2 := Rat.mul_nonneg hx2 c2'
        grind
  · rcases hz with hz|⟨hz0, hz1⟩
    · right
      unfold cr; rw [hy0]
      have := Rat.mul_pos hy1 hz
      grind
    · exfalso
      unfold cr at h
      rw [hz0] at h
      have := Rat.mul_nonneg hx2 (Rat.le_of_lt hz1)
      grind

/-! ### Negation exchanges the halves -/

def neg (P : Rat × Rat) : Rat × Rat := (-P.1, -P.2)

theorem cr_neg (P Q : Rat × Rat) : cr (neg P) (neg Q)=cr P Q := by
  unfold cr neg; grind

theorem up_neg (P : Rat × Rat) (hP : NZ P) (h : ¬ up P) : up (neg P) := by
  rcases not_up P hP h with h2|⟨h2, h1⟩
  · left; show 0 < -P.2; grind
  · right; refine ⟨by show -P.2 = 0; grind, by show 0 < -P.1; grind⟩

theorem down_trans (u v w : Rat × Rat) (nu : NZ u) (nv : NZ v) (nw : NZ w)
    (hu : ¬ up u) (hv : ¬ up v) (hw : ¬ up w) (h1 : 0<cr u v) (h2 : 0<cr v w) : 0<cr u w := by
  have := up_trans (neg u) (neg v) (neg w) (up_neg u nu hu) (up_neg v nv hv) (up_neg w nw hw)
    (by rw [cr_neg]; exact h1) (by rw [cr_neg]; exact h2)
  rwa [cr_neg] at this

theorem down_split (x y z : Rat × Rat) (nx : NZ x) (ny : NZ y) (nz : NZ z)
    (hx : ¬ up x) (hy : ¬ up y) (hz : ¬ up z) (h : 0<cr x z) : 0<cr x y ∨ 0<cr y z := by
  have := up_split (neg x) (neg y) (neg z) (up_neg x nx hx) (up_neg y ny hy) (up_neg z nz hz)
    (by rw [cr_neg]; exact h)
  rwa [cr_neg, cr_neg] at this

/-! ### The order -/

theorem lt_trans (u v w : Rat × Rat) (nu : NZ u) (nv : NZ v) (nw : NZ w)
    (h1 : lt u v) (h2 : lt v w) : lt u w := by
  rcases h1 with ⟨a1, a2⟩|⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩|⟨b1, b2⟩
  · exact absurd b1 a2
  · exact Or.inl ⟨a1, fun hw => a2 (b1.mpr hw)⟩
  · exact Or.inl ⟨a1.mpr b1, b2⟩
  · refine Or.inr ⟨a1.trans b1, ?_⟩
    by_cases hu : up u
    · exact up_trans u v w hu (a1.mp hu) (b1.mp (a1.mp hu)) a2 b2
    · exact down_trans u v w nu nv nw hu (fun h => hu (a1.mpr h)) (fun h => hu (a1.mpr (b1.mpr h))) a2 b2

theorem lt_split (x y z : Rat × Rat) (nx : NZ x) (ny : NZ y) (nz : NZ z)
    (h : lt x z) : lt x y ∨ lt y z := by
  rcases h with ⟨h1, h2⟩|⟨h1, h2⟩
  · by_cases hy : up y
    · exact Or.inr (Or.inl ⟨hy, h2⟩)
    · exact Or.inl (Or.inl ⟨h1, hy⟩)
  · by_cases hx : up x
    · have hz := h1.mp hx
      by_cases hy : up y
      · rcases up_split x y z hx hy hz h2 with c|c
        · exact Or.inl (Or.inr ⟨iff_of_true hx hy, c⟩)
        · exact Or.inr (Or.inr ⟨iff_of_true hy hz, c⟩)
      · exact Or.inl (Or.inl ⟨hx, hy⟩)
    · have hz : ¬ up z := fun h => hx (h1.mpr h)
      by_cases hy : up y
      · exact Or.inr (Or.inl ⟨hy, hz⟩)
      · rcases down_split x y z nx ny nz hx hy hz h2 with c|c
        · exact Or.inl (Or.inr ⟨iff_of_false hx hy, c⟩)
        · exact Or.inr (Or.inr ⟨iff_of_false hy hz, c⟩)

theorem lt_irrefl (u : Rat × Rat) : ¬ lt u u := by
  rintro (⟨h1, h2⟩|⟨_, h⟩)
  · exact h2 h1
  · unfold cr at h; grind

/-- A counterclockwise sector missing the reference direction is increasing. -/
theorem lt_step (a b : Rat × Rat) (hab : 0<cr a b) (hgap : 0<a.2 ∨ b.2<0) : lt a b := by
  rcases hgap with ha|hb
  · by_cases hbu : up b
    · exact Or.inr ⟨iff_of_true (Or.inl ha) hbu, hab⟩
    · exact Or.inl ⟨Or.inl ha, hbu⟩
  · have hbu : ¬ up b := by
      rintro (h|⟨h, _⟩)
      · grind
      · grind
    by_cases hau : up a
    · exact Or.inl ⟨hau, hbu⟩
    · exact Or.inr ⟨iff_of_false hau hbu, hab⟩

/-- A cone combination. -/
def comb (β γ : Rat) (a b : Rat × Rat) : Rat × Rat := (β*a.1+γ*b.1, β*a.2+γ*b.2)

theorem cr_comb_left (β γ : Rat) (a b : Rat × Rat) : cr (comb β γ a b) a=-(γ*cr a b) := by
  unfold cr comb; grind

theorem cr_comb_right (β γ : Rat) (a b : Rat × Rat) : cr b (comb β γ a b)=-(β*cr a b) := by
  unfold cr comb; grind

theorem nz_of_cr (a b : Rat × Rat) (h : 0<cr a b) : NZ a ∧ NZ b := by
  unfold NZ
  unfold cr at h
  constructor
  · by_cases h1 : a.1=0
    · by_cases h2 : a.2=0
      · rw [h1, h2] at h; grind
      · exact Or.inr h2
    · exact Or.inl h1
  · by_cases h1 : b.1=0
    · by_cases h2 : b.2=0
      · rw [h1, h2] at h; grind
      · exact Or.inr h2
    · exact Or.inl h1

/-- Nonzero vectors of the closed cone are not before its first ray. -/
theorem sector_lo (a b : Rat × Rat) (hab : 0<cr a b) (hgap : 0<a.2 ∨ b.2<0) (β γ : Rat)
    (hβ : 0≤β) (hγ : 0≤γ) (hv : NZ (comb β γ a b)) : ¬ lt (comb β γ a b) a := by
  have na := (nz_of_cr a b hab).1
  rintro (⟨hvu, hau⟩|⟨_, hc⟩)
  · have hb2 : b.2<0 := by
      rcases hgap with h|h
      · exact absurd (Or.inl h) hau
      · exact h
    have ha2 : a.2≤0 := by
      rcases not_up a na hau with h|⟨h, _⟩
      · exact Rat.le_of_lt h
      · rw [h]; exact Rat.le_refl
    have m1 : β*a.2≤0 := by have := Rat.mul_nonneg hβ (show 0 ≤ -a.2 by grind); grind
    have m2 : γ*b.2≤0 := by have := Rat.mul_nonneg hγ (show 0 ≤ -b.2 by grind); grind
    rcases hvu with h|⟨h0, h1⟩
    · show False; simp only [comb] at h; grind
    · simp only [comb] at h0 h1
      have e2 : γ*b.2=0 := by grind
      have hγ0 : γ=0 := by
        rcases Rat.mul_eq_zero.mp e2 with h|h
        · exact h
        · grind
      subst hγ0
      rcases not_up a na hau with h|⟨h, ha1⟩
      · have : β*a.2=0 := by grind
        rcases Rat.mul_eq_zero.mp this with hb0|hb0
        · subst hb0; grind
        · grind
      · have := Rat.mul_nonneg hβ (show 0 ≤ -a.1 by grind)
        grind
  · rw [cr_comb_left] at hc
    have := Rat.mul_nonneg hγ (Rat.le_of_lt hab)
    grind

/-- Nonzero vectors of the closed cone are not after its last ray. -/
theorem sector_hi (a b : Rat × Rat) (hab : 0<cr a b) (hgap : 0<a.2 ∨ b.2<0) (β γ : Rat)
    (hβ : 0≤β) (hγ : 0≤γ) (hv : NZ (comb β γ a b)) : ¬ lt b (comb β γ a b) := by
  have nb := (nz_of_cr a b hab).2
  rintro (⟨hbu, hvu⟩|⟨_, hc⟩)
  · have ha2 : 0<a.2 := by
      rcases hgap with h|h
      · exact h
      · exact absurd (up_nonneg b hbu) (by grind)
    have hb2 := up_nonneg b hbu
    rcases not_up _ hv hvu with h|⟨h0, h1⟩
    · simp only [comb] at h
      have := Rat.mul_nonneg hβ (Rat.le_of_lt ha2)
      have := Rat.mul_nonneg hγ hb2
      grind
    · simp only [comb] at h0 h1
      have m1 := Rat.mul_nonneg hβ (Rat.le_of_lt ha2)
      have m2 := Rat.mul_nonneg hγ hb2
      have e1 : β*a.2=0 := by grind
      have hβ0 : β=0 := by
        rcases Rat.mul_eq_zero.mp e1 with h|h
        · exact h
        · grind
      subst hβ0
      rcases hbu with hb|⟨hb0, hb1⟩
      · have : γ*b.2=0 := by grind
        rcases Rat.mul_eq_zero.mp this with hg0|hg0
        · subst hg0; grind
        · grind
      · have := Rat.mul_nonneg hγ (Rat.le_of_lt hb1)
        rcases tri γ 0 with g|g|g
        · grind
        · subst g; grind
        · have := Rat.mul_pos g hb1; grind
  · rw [cr_comb_right] at hc
    have := Rat.mul_nonneg hβ (Rat.le_of_lt hab)
    grind

/-! ### Fans in the reference frame -/

/-- **Non-consecutive sectors of a fan with a gap at `(1,0)` meet only at `0`.** -/
theorem fan_ref (R : Nat → Rat × Rat) (k : Nat)
    (hpos : ∀ i, 1≤i → i≤k → 0<cr (R (i-1)) (R i))
    (hgap : ∀ i, 1≤i → i≤k → 0<(R (i-1)).2 ∨ (R i).2<0)
    (i j : Nat) (hi : 1≤i) (hij : i+2≤j) (hj : j≤k) (β γ β' γ' : Rat)
    (hβ : 0≤β) (hγ : 0≤γ) (hβ' : 0≤β') (hγ' : 0≤γ')
    (heq : comb β γ (R (i-1)) (R i)=comb β' γ' (R (j-1)) (R j)) :
    ¬ NZ (comb β γ (R (i-1)) (R i)) := by
  intro hv
  have nzR : ∀ l, l≤k → NZ (R l) := by
    intro l hl
    by_cases h0 : l=0
    · subst h0; exact (nz_of_cr _ _ (hpos 1 (by omega) (by omega))).1
    · have := (nz_of_cr _ _ (hpos l (by omega) hl)).2; exact this
  have chain : ∀ n, ∀ a, a+n+1≤k → lt (R a) (R (a+n+1)) := by
    intro n
    induction n with
    | zero =>
      intro a ha
      have := lt_step _ _ (hpos (a+1) (by omega) (by omega)) (hgap (a+1) (by omega) (by omega))
      simpa using this
    | succ n ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 := lt_step _ _ (hpos (a+n+2) (by omega) (by omega)) (hgap (a+n+2) (by omega) (by omega))
      rw [show a+n+2-1=a+n+1 by omega] at h2
      exact lt_trans _ _ _ (nzR a (by omega)) (nzR _ (by omega)) (nzR _ (by omega)) h1
        (by rw [show a+(n+1)+1=a+n+2 by omega]; exact h2)
  have hlt : lt (R i) (R (j-1)) := by
    have := chain (j-1-i-1) i (by omega)
    rwa [show i+(j-1-i-1)+1=j-1 by omega] at this
  have s1 := sector_hi _ _ (hpos i hi (by omega)) (hgap i hi (by omega)) β γ hβ hγ hv
  have hv' : NZ (comb β' γ' (R (j-1)) (R j)) := by rw [← heq]; exact hv
  have s2 := sector_lo _ _ (hpos j (by omega) hj) (hgap j (by omega) hj) β' γ' hβ' hγ' hv'
  rw [← heq] at s2
  rcases lt_split _ _ _ (nzR i (by omega)) hv (nzR (j-1) (by omega)) hlt with h|h
  · exact s1 h
  · exact s2 h

/-! ### Rotation of a nonzero gap direction to `(1,0)` -/

def rot (d v : Rat × Rat) : Rat × Rat := (d.1*v.1+d.2*v.2, cr d v)

theorem cr_rot (d u v : Rat × Rat) : cr (rot d u) (rot d v)=(d.1*d.1+d.2*d.2)*cr u v := by
  unfold rot cr; grind

theorem rot_comb (d : Rat × Rat) (β γ : Rat) (a b : Rat × Rat) :
    rot d (comb β γ a b)=comb β γ (rot d a) (rot d b) := by
  unfold rot comb cr; ext <;> simp only <;> grind

theorem norm_pos (d : Rat × Rat) (hd : NZ d) : 0<d.1*d.1+d.2*d.2 := by
  have h1 : 0≤d.1*d.1 := by
    rcases tri d.1 0 with h|h|h
    · have := Rat.mul_pos (show 0 < -d.1 by grind) (show 0 < -d.1 by grind); grind
    · rw [h]; grind
    · exact Rat.le_of_lt (Rat.mul_pos h h)
  have h2 : 0≤d.2*d.2 := by
    rcases tri d.2 0 with h|h|h
    · have := Rat.mul_pos (show 0 < -d.2 by grind) (show 0 < -d.2 by grind); grind
    · rw [h]; grind
    · exact Rat.le_of_lt (Rat.mul_pos h h)
  rcases hd with h|h
  · have : 0<d.1*d.1 := by
      rcases tri d.1 0 with e|e|e
      · have := Rat.mul_pos (show 0 < -d.1 by grind) (show 0 < -d.1 by grind); grind
      · exact absurd e h
      · exact Rat.mul_pos e e
    grind
  · have : 0<d.2*d.2 := by
      rcases tri d.2 0 with e|e|e
      · have := Rat.mul_pos (show 0 < -d.2 by grind) (show 0 < -d.2 by grind); grind
      · exact absurd e h
      · exact Rat.mul_pos e e
    grind

theorem nz_of_rot (d v : Rat × Rat) (hd : NZ d) (h : NZ v) : NZ (rot d v) := by
  have hn := norm_pos d hd
  unfold NZ rot cr
  unfold NZ at h
  by_cases h1 : d.1*v.1+d.2*v.2=0
  · by_cases h2 : d.1*v.2-d.2*v.1=0
    · exfalso
      have e1 : (d.1*d.1+d.2*d.2)*v.1=0 := by grind
      have e2 : (d.1*d.1+d.2*d.2)*v.2=0 := by grind
      rcases Rat.mul_eq_zero.mp e1 with z|z
      · grind
      · rcases Rat.mul_eq_zero.mp e2 with z'|z'
        · grind
        · rcases h with h|h
          · exact h z
          · exact h z'
    · exact Or.inr h2
  · exact Or.inl h1

/-- **The gap lemma for an arbitrary nonzero gap direction.** -/
theorem fan_cone_disjoint (r : Nat → Rat × Rat) (k : Nat) (d : Rat × Rat) (hd : NZ d)
    (hpos : ∀ i, 1≤i → i≤k → 0<cr (r (i-1)) (r i))
    (hgap : ∀ i, 1≤i → i≤k → ¬(0≤cr (r (i-1)) d ∧ 0≤cr d (r i)))
    (i j : Nat) (hi : 1≤i) (hij : i+2≤j) (hj : j≤k) (β γ β' γ' : Rat)
    (hβ : 0≤β) (hγ : 0≤γ) (hβ' : 0≤β') (hγ' : 0≤γ')
    (heq : comb β γ (r (i-1)) (r i)=comb β' γ' (r (j-1)) (r j)) :
    ¬ NZ (comb β γ (r (i-1)) (r i)) := by
  intro hv
  have hn := norm_pos d hd
  refine fan_ref (fun l => rot d (r l)) k (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) i j hi hij hj β γ β' γ'
    hβ hγ hβ' hγ' (by rw [← rot_comb, ← rot_comb, heq]) (by rw [← rot_comb]; exact nz_of_rot d _ hd hv)
  · show 0<cr (rot d (r (i-1))) (rot d (r i))
    rw [cr_rot]; exact Rat.mul_pos hn (hpos i h1 h2)
  · show 0<cr d (r (i-1)) ∨ cr d (r i)<0
    have hg := hgap i h1 h2
    have e : cr (r (i-1)) d=-cr d (r (i-1)) := by unfold cr; grind
    rw [e] at hg
    by_cases c1 : 0<cr d (r (i-1))
    · exact Or.inl c1
    · right
      rcases tri (cr d (r i)) 0 with c|c|c
      · exact c
      · exact absurd ⟨by grind, by rw [c]; exact Rat.le_refl⟩ hg
      · exact absurd ⟨by grind, Rat.le_of_lt c⟩ hg

/-! ### Developed fans: closed contact only at the apex -/

def vsub (p o : Point Rat) : Rat × Rat := (p.1-o.1, p.2-o.2)

theorem orient_cr (o a b : Point Rat) : orient o a b=cr (vsub a o) (vsub b o) := by
  show (a.1-o.1)*(b.2-o.2)-(a.2-o.2)*(b.1-o.1)=_
  unfold cr vsub; rfl

theorem closed_comb (o a b p : Point Rat) (h : Closed (⟨o, a, b⟩ : Triangle Rat) p) :
    ∃ β γ : Rat, 0≤β ∧ 0≤γ ∧ vsub p o=comb β γ (vsub a o) (vsub b o) := by
  obtain ⟨α, β, γ, _, hβ, hγ, hs, hp⟩ := h
  refine ⟨β, γ, hβ, hγ, ?_⟩
  rw [hp]
  show ((α*o.1+β*a.1+γ*b.1)-o.1, (α*o.2+β*a.2+γ*b.2)-o.2)=_
  unfold comb vsub
  have hα : α=1-β-γ := by grind
  subst hα
  ext <;> simp only <;> grind

/-- **Lemma F, algebraic form.** In a developed fan `o; A 0, …, A k` with counterclockwise faces
`(o, A (i-1), A i)` and a gap point `G ≠ o` outside every closed sector, two non-consecutive fan
faces meet only at the apex, so they are `ContactGlued` for any mask marking corner `0`. -/
theorem fan_contact (o G : Point Rat) (A : Nat → Point Rat) (k : Nat) (hG : G≠o)
    (hccw : ∀ i, 1≤i → i≤k → Counterclockwise (⟨o, A (i-1), A i⟩ : Triangle Rat))
    (hgap : ∀ i, 1≤i → i≤k → ¬(0≤orient o (A (i-1)) G ∧ 0≤orient o G (A i)))
    (i j : Nat) (hi : 1≤i) (hij : i+2≤j) (hj : j≤k) (g : Fin 3 → Bool) (hg : g 0=true) :
    ContactGlued (⟨o, A (i-1), A i⟩ : Triangle Rat) ⟨o, A (j-1), A j⟩ g := by
  intro p hs ht
  obtain ⟨β, γ, hβ, hγ, e1⟩ := closed_comb _ _ _ _ hs
  obtain ⟨β', γ', hβ', hγ', e2⟩ := closed_comb _ _ _ _ ht
  have hd : NZ (vsub G o) := by
    unfold NZ vsub
    by_cases h1 : G.1-o.1=0
    · by_cases h2 : G.2-o.2=0
      · exfalso; apply hG; ext <;> grind
      · exact Or.inr h2
    · exact Or.inl h1
  have key := fan_cone_disjoint (fun l => vsub (A l) o) k (vsub G o) hd
    (fun i h1 h2 => by have := hccw i h1 h2; unfold Counterclockwise at this; rwa [orient_cr] at this)
    (fun i h1 h2 => by have := hgap i h1 h2; rwa [orient_cr, orient_cr] at this)
    i j hi hij hj β γ β' γ' hβ hγ hβ' hγ' (by rw [← e1, ← e2])
  rw [← e1] at key
  have hpo : p=o := by
    unfold NZ vsub at key
    have h1 : p.1-o.1=0 := Classical.byContradiction fun h => key (Or.inl h)
    have h2 : p.2-o.2=0 := Classical.byContradiction fun h => key (Or.inr h)
    ext <;> grind
  subst hpo
  refine ⟨1, 0, 0, Rat.le_of_lt (by decide), Rat.le_refl, Rat.le_refl, by grind, ?_, ?_⟩
  · show p=(1*p.1+0*(A (i-1)).1+0*(A i).1, 1*p.2+0*(A (i-1)).2+0*(A i).2)
    ext <;> simp only <;> grind
  · intro c hc
    rcases ClosedContact.fin3_cases c with rfl|rfl|rfl
    · rw [hg] at hc; cases hc
    · rfl
    · rfl

end ConvexUnfolding.SectionI.Strong.FanOrder
