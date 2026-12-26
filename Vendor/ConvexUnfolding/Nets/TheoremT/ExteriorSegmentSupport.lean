module

public import ConvexUnfolding.Nets.TheoremT.ExteriorSupportingLine
public import ConvexUnfolding.Nets.TheoremT.ExteriorSegments

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Crossing-segment witnesses on a separating line are common corners
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionK.ExteriorAtlas

theorem segment_end_or_open (a b p : Q2) (h : OnSegment a b p) :
    p=a ∨ p=b ∨ ∃ t : Rat, 0<t ∧ t<1 ∧ p=betweenPt a b t := by
  obtain ⟨t,ht,ht',eq⟩ := h
  by_cases h0 : t=0
  · exact Or.inl (by rw [eq,h0]; apply Prod.ext <;> unfold betweenPt <;> grind)
  by_cases h1 : t=1
  · apply Or.inr $ Or.inl ?_
    rw [eq,h1]; apply Prod.ext <;> unfold betweenPt <;> grind
  exact Or.inr (Or.inr ⟨t,by grind,by grind,eq⟩)

theorem vertex_segment_end (s t : Triangle Rat) (h : NoProperVertex s t)
    (p a b : Q2) (hp : p∈corners3 s) (ha : a∈corners3 t) (hb : b∈corners3 t)
    (hne : a≠b) (ht : OnSegment a b p) : p=a ∨ p=b := by
  rcases segment_end_or_open a b p ht with h'|h'|ho
  · exact Or.inl h'
  · exact Or.inr h'
  · exact False.elim (h p hp ⟨a,ha,b,hb,hne,ho⟩)

theorem projection_between (u v : Rat) (a b : Q2) (t : Rat) :
    projection u v (betweenPt a b t)=(1-t)*projection u v a+t*projection u v b := by
  unfold projection betweenPt; grind

theorem weighted_interval_le (a b r t : Rat) (ha : a≤r) (hb : b≤r) (ht : 0≤t) (ht' : t≤1) :
    (1-t)*a+t*b≤r := by
  have h1 := Rat.mul_le_mul_of_nonneg_left ha (show 0≤1-t by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_left hb ht
  grind

theorem weighted_interval_ge (a b r t : Rat) (ha : r≤a) (hb : r≤b) (ht : 0≤t) (ht' : t≤1) :
    r≤(1-t)*a+t*b := by
  have h1 := Rat.mul_le_mul_of_nonneg_left ha (show 0≤1-t by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_left hb ht
  grind

theorem equal_at_interior_extreme (a b r t : Rat) (ha : a≤r) (hb : b≤r)
    (ht : 0<t) (ht' : t<1) (he : (1-t)*a+t*b=r) : a=b := by
  have hA := Rat.mul_nonneg (show 0≤1-t by grind) (show 0≤r-a by grind)
  have hB := Rat.mul_nonneg (Rat.le_of_lt ht) (show 0≤r-b by grind)
  have ha' := (Rat.mul_eq_zero.mp (show (1-t)*(r-a)=0 by grind)).resolve_left (show 1-t≠0 by grind)
  have hb' := (Rat.mul_eq_zero.mp (show t*(r-b)=0 by grind)).resolve_left (Rat.ne_of_gt ht)
  grind

theorem proper_supported_parallel (s t : Triangle Rat) (u v : Rat) (hn : u≠0 ∨ v≠0)
    (h : Supports s t u v) (a b c d p : Q2)
    (ha : a∈corners3 s) (hb : b∈corners3 s) (hc : c∈corners3 t) (hd : d∈corners3 t)
    (k l : Rat) (hk : 0<k) (hl : 0<l) (hk' : k<1) (hl' : l<1)
    (hA : p=betweenPt a b k) (hB : p=betweenPt c d l) : det2 (sub2 b a) (sub2 d c)=0 := by
  let P := projection u v
  have h1 : P p=(1-k)*P a+k*P b := (congrArg P hA).trans (projection_between u v _ _ _)
  have h2 : P p=(1-l)*P c+l*P d := (congrArg P hB).trans (projection_between u v _ _ _)
  have below (z : Q2) (hz : z∈corners3 s) : P z≤P p := by
    rw [h2]; exact weighted_interval_ge _ _ _ _ (h _ hz _ hc) (h _ hz _ hd) (by grind) (by grind)
  have above (z : Q2) (hz : z∈corners3 t) : P p≤P z := by
    rw [h1]; exact weighted_interval_le _ _ _ _ (h _ ha _ hz) (h _ hb _ hz) (by grind) (by grind)
  have hlA := equal_at_interior_extreme _ _ _ _ (below a ha) (below b hb) hk hk' h1.symm
  have hC := above c hc
  have hD := above d hd
  have hlB := equal_at_interior_extreme (-P c) (-P d) (-P p) l (by grind) (by grind) hl hl' (by grind)
  exact projection_parallel u v hn a b c d hlA (by change P c=P d; grind)

theorem segment_inter_common (s t : Triangle Rat) (u v : Rat) (hn : u≠0 ∨ v≠0)
    (h : Supports s t u v) (hs : NoProperVertex s t) (ht : NoProperVertex t s)
    (a b c d p : Q2) (hab : a≠b) (hcd : c≠d)
    (ha : a∈corners3 s) (hb : b∈corners3 s) (hc : c∈corners3 t) (hd : d∈corners3 t)
    (hp : p∈segInter a b c d) : p∈corners3 s ∧ p∈corners3 t := by
  obtain ⟨hA,hB,hor⟩ := seg_inter_spec a b c d p hab hcd hp
  have fromS (hp : p∈corners3 s) : p∈corners3 s ∧ p∈corners3 t := by
    rcases vertex_segment_end s t hs _ _ _ hp hc hd hcd hB with h|h
    · exact ⟨hp,h ▸ hc⟩
    · exact ⟨hp,h ▸ hd⟩
  have fromT (hp : p∈corners3 t) : p∈corners3 s ∧ p∈corners3 t := by
    rcases vertex_segment_end t s ht _ _ _ hp ha hb hab hA with h|h
    · exact ⟨h ▸ ha,hp⟩
    · exact ⟨h ▸ hb,hp⟩
  rcases segment_end_or_open a b p hA with h|h|⟨k,hk,hk',hAk⟩
  · exact fromS (h ▸ ha)
  · exact fromS (h ▸ hb)
  rcases segment_end_or_open c d p hB with h|h|⟨l,hl,hl',hBl⟩
  · exact fromT (h ▸ hc)
  · exact fromT (h ▸ hd)
  rcases hor with h|h|h|h|he
  · exact fromS (h ▸ ha)
  · exact fromS (h ▸ hb)
  · exact fromT (h ▸ hc)
  · exact fromT (h ▸ hd)
  · exact False.elim (he (proper_supported_parallel s t u v hn h _ _ _ _ _ ha hb hc hd k l hk hl hk' hl' hAk hBl))

#print axioms segment_inter_common
end ConvexUnfolding.SectionK.ExteriorSAT
