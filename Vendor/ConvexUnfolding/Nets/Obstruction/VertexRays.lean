module

public import ConvexUnfolding.Nets.Fibers.FwdTri
public import ConvexUnfolding.Nets.Strong.FanOrder
public import ConvexUnfolding.Nets.Strong.HingeContact

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Closed contact at a shared corner

Weak acceptance already excludes intersecting triangle interiors in every
development quantified by the strong contact obligation. In that setting
excess contact between two triangles sharing a vertex requires two outgoing
rays to coincide. Four determinant/dot-product tests suffice, including when
a pair of opposing rays lies on the same line.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.VertexRays

open ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.Strong
open FanOrder (vsub cr comb rot NZ)

/-- The two vectors do not point along the same open ray. This definition
also admits a zero vector, which cannot contribute a nonapex point. -/
def RaysApart (o a b : Point Rat) : Prop :=
  orient o a b ≠ 0 ∨ (rot (vsub a o) (vsub b o)).1 ≤ 0

private theorem apart_symm {o a b : Point Rat} (h : RaysApart o a b) : RaysApart o b a := by
  unfold RaysApart at *
  rcases h with h|h
  · left
    have he : orient o b a = -orient o a b := by unfold orient; grind
    grind
  · right
    have he : (rot (vsub b o) (vsub a o)).1 = (rot (vsub a o) (vsub b o)).1 := by
      unfold rot; grind
    exact he ▸ h

private theorem nonpositive_product {w v : Rat} (hw : 0 ≤ w) (hv : v ≤ 0) : w*v ≤ 0 := by
  have := Rat.mul_nonneg hw (show 0 ≤ -v by grind)
  grind

private theorem zero_weights {b c d s u v : Rat} (hb : 0 < b) (hc : c ≤ 0) (hd : d ≤ 0)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v) (he : s*b = u*c + v*d) :
    s = 0 ∧ u*c = 0 ∧ v*d = 0 := by
  have := Rat.mul_nonneg hs (Rat.le_of_lt hb)
  have := nonpositive_product hu hc
  have := nonpositive_product hv hd
  have hz : s*b=0 := by grind
  have hsz := (Rat.mul_eq_zero.mp hz).resolve_right (by grind)
  exact ⟨hsz, by grind, by grind⟩

private theorem x_nonpositive {w : Rat} {p : Point Rat}
    (hw : 0 ≤ w) (hz : w*p.2 = 0) (h : p.2 ≠ 0 ∨ p.1 ≤ 0) :
    w*p.1 ≤ 0 := by
  rcases h with hn|hx
  · have e := (Rat.mul_eq_zero.mp hz).resolve_right hn
    rw [e]; simp
  · exact nonpositive_product hw hx

private theorem axis_weights (a b c d : Point Rat) (r s u v : Rat)
    (ha : 0 < a.1) (ha0 : a.2 = 0)
    (hside : (0 < b.2 ∧ c.2 ≤ 0 ∧ d.2 ≤ 0) ∨ (b.2 < 0 ∧ 0 ≤ c.2 ∧ 0 ≤ d.2))
    (hc : c.2 ≠ 0 ∨ c.1 ≤ 0) (hd : d.2 ≠ 0 ∨ d.1 ≤ 0)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : comb r s a b = comb u v c d) : r = 0 ∧ s = 0 := by
  have hy := congrArg Prod.snd he
  change r*a.2+s*b.2 = u*c.2+v*d.2 at hy
  have hx := congrArg Prod.fst he
  change r*a.1+s*b.1 = u*c.1+v*d.1 at hx
  have hz : s=0 ∧ u*c.2=0 ∧ v*d.2=0 := by
    rcases hside with ⟨hb, hcy, hdy⟩|⟨hb, hcy, hdy⟩
    · exact zero_weights hb hcy hdy hs hu hv (by grind)
    · obtain ⟨h0, h1, h2⟩ := zero_weights
        (show 0 < -b.2 by grind) (show -c.2 ≤ 0 by grind) (show -d.2 ≤ 0 by grind)
        hs hu hv (by grind)
      exact ⟨h0, by grind, by grind⟩
  have := x_nonpositive hu hz.2.1 hc
  have := x_nonpositive hv hz.2.2 hd
  have := Rat.mul_nonneg hr (Rat.le_of_lt ha)
  have hz' : r*a.1=0 := by grind
  exact ⟨(Rat.mul_eq_zero.mp hz').resolve_right (by grind), hz.1⟩

private theorem exposed_ray (o a b c d p : Point Rat)
    (hside : (0 < orient o a b ∧ orient o a c ≤ 0 ∧ orient o a d ≤ 0) ∨
      (orient o a b < 0 ∧ 0 ≤ orient o a c ∧ 0 ≤ orient o a d))
    (hc : RaysApart o a c) (hd : RaysApart o a d)
    (hps : Closed (⟨o,a,b⟩ : Triangle Rat) p) (hpt : Closed (⟨o,c,d⟩ : Triangle Rat) p) :
    p = o := by
  obtain ⟨r, s, hr, hs, he⟩ := FanOrder.closed_comb _ _ _ _ hps
  obtain ⟨u, v, hu, hv, he'⟩ := FanOrder.closed_comb _ _ _ _ hpt
  let A := vsub a o
  let B := vsub b o
  let C := vsub c o
  let D := vsub d o
  have hn : orient o a b ≠ 0 := by rcases hside with h|h <;> grind
  have hnz : NZ A := by
    unfold NZ A vsub
    change a.1-o.1 ≠ 0 ∨ a.2-o.2 ≠ 0
    by_cases h : a.1-o.1=0
    · right; intro h'; apply hn; unfold orient; grind
    · exact Or.inl h
  have eqv : comb r s A B = comb u v C D := he.symm.trans he'
  have eqr := congrArg (rot A) eqv
  rw [FanOrder.rot_comb, FanOrder.rot_comb] at eqr
  have ha0 : (rot A A).2=0 := by change cr A A=0; unfold cr; grind
  have hrot (z : Point Rat) : (rot A (vsub z o)).2 = orient o a z :=
    (FanOrder.orient_cr o a z).symm
  have hdir (z : Point Rat) (h : RaysApart o a z) :
      (rot A (vsub z o)).2 ≠ 0 ∨ (rot A (vsub z o)).1 ≤ 0 := by
    rw [hrot]
    exact h
  have hrotSide : (0 < (rot A B).2 ∧ (rot A C).2 ≤ 0 ∧ (rot A D).2 ≤ 0) ∨
      ((rot A B).2 < 0 ∧ 0 ≤ (rot A C).2 ∧ 0 ≤ (rot A D).2) := by
    dsimp only [B,C,D]
    simpa only [hrot] using hside
  obtain ⟨h0,h1⟩ := axis_weights _ _ _ _ r s u v (FanOrder.norm_pos A hnz) ha0
    hrotSide (hdir c hc) (hdir d hd) hr hs hu hv eqr
  have px := congrArg Prod.fst he
  have py := congrArg Prod.snd he
  change p.1-o.1=r*(a.1-o.1)+s*(b.1-o.1) at px
  change p.2-o.2=r*(a.2-o.2)+s*(b.2-o.2) at py
  apply Prod.ext <;> grind

private theorem apex_of_edge (o a b c d p : Point Rat)
    (hs : Counterclockwise (⟨o,a,b⟩ : Triangle Rat))
    (hac : RaysApart o a c) (had : RaysApart o a d)
    (hbc : RaysApart o b c) (hbd : RaysApart o b d)
    (he : ExteriorCorners o a (⟨o,c,d⟩ : Triangle Rat) ∨
          ExteriorCorners a b (⟨o,c,d⟩ : Triangle Rat) ∨
          ExteriorCorners b o (⟨o,c,d⟩ : Triangle Rat))
    (hps : Closed (⟨o,a,b⟩ : Triangle Rat) p) (hpt : Closed (⟨o,c,d⟩ : Triangle Rat) p) :
    p=o := by
  change 0 < orient o a b at hs
  rcases he with h|h|h
  · exact exposed_ray o a b c d p (Or.inl ⟨hs, h.2.1, h.2.2⟩) hac had hps hpt
  · have e : orient a b o = orient o a b := by unfold orient; grind
    have hz : orient a b o ≤ 0 := h.1
    grind
  · have e (z : Point Rat) : orient b o z = -orient o b z := by unfold orient; grind
    have es : orient o b a = -orient o a b := by unfold orient; grind
    have e1 : orient b o c ≤ 0 := h.2.1
    have e2 : orient b o d ≤ 0 := h.2.2
    rw [e] at e1 e2
    exact exposed_ray o b a c d p (Or.inr ⟨by grind, by grind, by grind⟩) hbc hbd
      (HingeContact.closed_swap23 o a b p hps) hpt

/-- For two weakly disjoint, counterclockwise faces sharing their marked
corner, four outgoing-ray comparisons imply the strong pair conclusion. -/
theorem contact_of_apart_rays (o a b c d : Point Rat) (g : Fin 3 → Bool) (hg : g 0 = true)
    (hs : Counterclockwise (⟨o,a,b⟩ : Triangle Rat))
    (ht : Counterclockwise (⟨o,c,d⟩ : Triangle Rat))
    (hw : InteriorsDisjoint (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩)
    (hac : RaysApart o a c) (had : RaysApart o a d)
    (hbc : RaysApart o b c) (hbd : RaysApart o b d) :
    ClosedContact.ContactGlued (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ g := by
  have hsep := (SectionI.Fib.FwdT.interiorsDisjoint_iff_edgeSeparated _ _ hs ht).mp hw
  intro p hps hpt
  have hpo : p=o := by
    rcases hsep with h|h|h|h|h|h
    · exact apex_of_edge _ _ _ _ _ _ hs hac had hbc hbd (Or.inl h) hps hpt
    · exact apex_of_edge _ _ _ _ _ _ hs hac had hbc hbd (Or.inr (Or.inl h)) hps hpt
    · exact apex_of_edge _ _ _ _ _ _ hs hac had hbc hbd (Or.inr (Or.inr h)) hps hpt
    · exact apex_of_edge _ _ _ _ _ _ ht (apart_symm hac) (apart_symm hbc) (apart_symm had)
        (apart_symm hbd) (Or.inl h) hpt hps
    · exact apex_of_edge _ _ _ _ _ _ ht (apart_symm hac) (apart_symm hbc) (apart_symm had)
        (apart_symm hbd) (Or.inr (Or.inl h)) hpt hps
    · exact apex_of_edge _ _ _ _ _ _ ht (apart_symm hac) (apart_symm hbc) (apart_symm had)
        (apart_symm hbd) (Or.inr (Or.inr h)) hpt hps
  rw [hpo]
  exact StrictCert.inHull_corner _ g 0 hg

end ConvexUnfolding.SectionJ.VertexRays

#print axioms ConvexUnfolding.SectionJ.VertexRays.contact_of_apart_rays
