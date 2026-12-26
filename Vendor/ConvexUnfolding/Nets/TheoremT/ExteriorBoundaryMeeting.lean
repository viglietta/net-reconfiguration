module

public import ConvexUnfolding.Nets.TheoremT.ExteriorSegmentSupport

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Closed intersection along a supporting line contains a common corner

Open-edge exclusion is used at the endpoint of one of two intersecting
collinear segments.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionK.ExteriorAtlas

theorem normalized_parameter (a b : Q2) (hab : a≠b) (s t : Rat)
    (h : betweenPt a b s=betweenPt a b t) : s=t := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [betweenPt] at h1 h2
  by_cases he : s=t
  · exact he
  · have hneq : s-t≠0 := by grind
    have hx := (Rat.mul_eq_zero.mp (show (s-t)*(b.1-a.1)=0 by grind)).resolve_left hneq
    have hy := (Rat.mul_eq_zero.mp (show (s-t)*(b.2-a.2)=0 by grind)).resolve_left hneq
    exact False.elim (hab (by apply Prod.ext <;> grind))

theorem segment_composition (a b : Q2) (s t r : Rat) :
    betweenPt (betweenPt a b s) (betweenPt a b t) r=betweenPt a b ((1-r)*s+r*t) := by
  apply Prod.ext <;> unfold betweenPt <;> grind

theorem line_parameter (u v : Rat) (hn : u≠0 ∨ v≠0) (a b c : Q2) (hab : a≠b)
    (ha : projection u v a=projection u v b) (hc : projection u v a=projection u v c) :
    ∃ t, c=betweenPt a b t := by
  have hh := projection_parallel u v hn a b a c ha hc
  have hd : sub2 b a≠(0,0) := by
    intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply hab
    apply Prod.ext <;> simp only [sub2] at * <;> grind
  obtain ⟨t,ht⟩ := exact_multiple _ _ hd hh
  have h1 := congrArg Prod.fst ht
  have h2 := congrArg Prod.snd ht
  exact ⟨t,by apply Prod.ext <;> simp only [scale2,sub2,betweenPt] at * <;> grind⟩

theorem zero_interpolation (a b : Rat) (ha : a<0) (hb : 0<b) :
    ∃ r : Rat, 0≤r ∧ r≤1 ∧ (1-r)*a+r*b=0 := by
  have hd : 0<b-a := by grind
  let r := (-a)/(b-a)
  have he : r*(b-a)= -a := Rat.div_mul_cancel (a:= -a) (Rat.ne_of_gt hd)
  have hp : 0<r := Rat.mul_pos (by grind) (Rat.inv_pos.mpr hd)
  have hf : r<1 := (Rat.div_lt_iff hd).mpr (by grind)
  exact ⟨r,Rat.le_of_lt hp,Rat.le_of_lt hf,by grind⟩

theorem intersecting_intervals (a b r : Rat) (hr : 0≤r) (hr' : r≤1)
    (hlo : 0≤(1-r)*a+r*b) (hhi : (1-r)*a+r*b≤1) :
    (0≤a ∧ a≤1) ∨ (0≤b ∧ b≤1) ∨ ∃ s : Rat, 0≤s ∧ s≤1 ∧ (1-s)*a+s*b=0 := by
  by_cases ha : 0≤a ∧ a≤1
  · exact Or.inl ha
  by_cases hb : 0≤b ∧ b≤1
  · exact Or.inr (Or.inl hb)
  apply Or.inr $ Or.inr ?_
  by_cases hab : a≤b
  · have h1 := weighted_interval_le a b b r hab (by grind) hr hr'
    have h2 := weighted_interval_ge a b a r (by grind) hab hr hr'
    exact zero_interpolation a b (by grind) (by grind)
  · have h1 := weighted_interval_le a b a r (by grind) (by grind) hr hr'
    have h2 := weighted_interval_ge a b b r (by grind) (by grind) hr hr'
    obtain ⟨s,h1,h2,hs⟩ := zero_interpolation b a (by grind) (by grind)
    exact ⟨1-s,by grind,by grind,by grind⟩

theorem collinear_end_meeting (s t : Triangle Rat) (u v : Rat) (hn : u≠0 ∨ v≠0)
    (hS : NoProperVertex s t) (hT : NoProperVertex t s) (a b c d p : Q2)
    (ha : a∈corners3 s) (hb : b∈corners3 s) (hc : c∈corners3 t) (hd : d∈corners3 t)
    (hab : a≠b) (hcd : c≠d) (hA : OnSegment a b p) (hB : OnSegment c d p)
    (hab' : projection u v a=projection u v b) (hac : projection u v a=projection u v c)
    (had : projection u v a=projection u v d) :
    ∃ z∈corners3 s, z∈corners3 t := by
  obtain ⟨ka,hka⟩ := line_parameter u v hn a b c hab hab' hac
  obtain ⟨kb,hkb⟩ := line_parameter u v hn a b d hab hab' had
  obtain ⟨l,hl,hl',hBl⟩ := hB
  obtain ⟨k,hk,hk',hAk⟩ := hA
  have he : k=(1-l)*ka+l*kb := normalized_parameter a b hab _ _ (by
    rw [←hAk,hBl,hka,hkb,segment_composition])
  have vertex (z : Q2) (hz : z∈corners3 t) (i : Rat) (hz' : z=betweenPt a b i) (hi : 0≤i ∧ i≤1) :
      ∃ x∈corners3 s, x∈corners3 t := by
    rcases vertex_segment_end t s hT z a b hz ha hb hab ⟨i,hi.1,hi.2,hz'⟩ with h|h
    · exact ⟨z,h ▸ ha,hz⟩
    · exact ⟨z,h ▸ hb,hz⟩
  rcases intersecting_intervals ka kb l hl hl' (by grind) (by grind) with h|h|⟨r,hr,hr',her⟩
  · exact vertex c hc ka hka h
  · exact vertex d hd kb hkb h
  · have hz : a=betweenPt c d r := by
      rw [hka,hkb,segment_composition,her]
      apply Prod.ext <;> unfold betweenPt <;> grind
    rcases vertex_segment_end s t hS a c d ha hc hd hcd ⟨r,hr,hr',hz⟩ with h|h
    · exact ⟨a,ha,h ▸ hc⟩
    · exact ⟨a,ha,h ▸ hd⟩

theorem supported_closed_meeting (s t : Triangle Rat) (hs : Counterclockwise s) (ht : Counterclockwise t)
    (u v : Rat) (hn : u≠0 ∨ v≠0) (h : Supports s t u v) (hS : NoProperVertex s t)
    (hT : NoProperVertex t s) (p : Q2) (hp : Closed s p) (hq : Closed t p) :
    ∃ z∈corners3 s, z∈corners3 t := by
  have h' := support_reverse s t u v h
  have hn' : -u≠0 ∨ -v≠0 := by grind
  rcases closed_boundary_form s p hp (support_left_boundary s t hs u v hn h p hq) with hpt|hseg
  · exact ⟨p,hpt,supported_vertex_common s t ht u v hn h hS p hpt hq⟩
  rcases closed_boundary_form t p hq (support_left_boundary t s ht (-u) (-v) hn' h' p hp) with hpt|hseg'
  · exact ⟨p,supported_vertex_common t s hs (-u) (-v) hn' h' hT p hpt hp,hpt⟩
  obtain ⟨a,ha,b,hb,hab,k,hk,hk',hAk⟩ := hseg
  obtain ⟨c,hc,d,hd,hcd,l,hl,hl',hBl⟩ := hseg'
  let P := projection u v
  have ha' : P a≤P p := projection_closed_ge t p hq u v _ (h a ha)
  have hb' : P b≤P p := projection_closed_ge t p hq u v _ (h b hb)
  have hc' : P p≤P c := projection_closed_le s p hp u v _ (fun a ha => h a ha c hc)
  have hd' : P p≤P d := projection_closed_le s p hp u v _ (fun a ha => h a ha d hd)
  have h1 : P p=(1-k)*P a+k*P b := (congrArg P hAk).trans (projection_between u v _ _ _)
  have h2 : P p=(1-l)*P c+l*P d := (congrArg P hBl).trans (projection_between u v _ _ _)
  have hab' := equal_at_interior_extreme _ _ _ _ ha' hb' hk hk' h1.symm
  have hcd' := equal_at_interior_extreme (-P c) (-P d) (-P p) l (by grind) (by grind) hl hl' (by grind)
  have hcd'' : P c=P d := by grind
  rw [hab'] at h1
  rw [hcd''] at h2
  exact collinear_end_meeting s t u v hn hS hT a b c d p ha hb hc hd hab hcd
    ⟨k,by grind,by grind,hAk⟩ ⟨l,by grind,by grind,hBl⟩ hab'
    (by change P a=P c; grind) (by change P a=P d; grind)

#print axioms supported_closed_meeting
end ConvexUnfolding.SectionK.ExteriorSAT
