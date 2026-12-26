module

public import ConvexUnfolding.Development.PlaneRigidity
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasLogic
public import ConvexUnfolding.Nets.Exterior.CrossAssembly
public import ConvexUnfolding.Nets.Exterior.X1Rescale

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Literal segment-intersection results lie on both closed segments
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.ExteriorAtlas

def OnSegment (u v p : Q2) := ∃ t : Rat, 0≤t ∧ t≤1 ∧ p=betweenPt u v t

theorem exact_multiple (d w : Q2) (hd : d≠(0,0)) (h : det2 d w=0) :
    ∃ t : Rat, w=scale2 t d := by
  rcases d with ⟨a,b⟩
  rcases w with ⟨x,y⟩
  change a*y-b*x=0 at h
  by_cases hx : a=0
  · have hb : b≠0 := by intro he; exact hd (by rw [hx,he])
    refine ⟨y/b,?_⟩
    have hq := Rat.div_mul_cancel (a:=y) hb
    have hz : b*x=0 := by grind
    have h0 : x=0 := (Rat.mul_eq_zero.mp hz).resolve_left hb
    apply Prod.ext <;> simp only [scale2,hx,h0,Rat.mul_zero,hq]
  · refine ⟨x/a,?_⟩
    have hq := Rat.div_mul_cancel (a:=x) hx
    have h0 : a*(y-(x/a)*b)=0 := by grind
    have hz := (Rat.mul_eq_zero.mp h0).resolve_left hx
    apply Prod.ext <;> simp only [scale2,hq] <;> grind

theorem inside_seg_spec (p a b : Q2) (hab : a≠b) (h : insideSeg p a b=true) : OnSegment a b p := by
  simp only [insideSeg,Bool.and_eq_true,decide_eq_true_eq] at h
  have hd : sub2 b a≠(0,0) := by
    intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply hab
    apply Prod.ext <;> simp only [sub2] at * <;> grind
  obtain ⟨t,ht⟩ := exact_multiple _ _ hd h.1
  have he : p=betweenPt a b t := by
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg Prod.snd ht
    apply Prod.ext <;> simp only [sub2,scale2,betweenPt] at * <;> grind
  have hlen : 0<(b.1-a.1)*(b.1-a.1)+(b.2-a.2)*(b.2-a.2) := by
    have hx := ConvexUnfolding.PlaneRigidity.square_nonnegative (b.1-a.1)
    have hy := ConvexUnfolding.PlaneRigidity.square_nonnegative (b.2-a.2)
    have hz := ConvexUnfolding.PlaneRigidity.sq_nonzero (sub2 b a) hd
    change (b.1-a.1)*(b.1-a.1)+(b.2-a.2)*(b.2-a.2)≠0 at hz
    grind
  have hdot : dot2 (sub2 p a) (sub2 p b)=
      (t*(t-1))*((b.1-a.1)*(b.1-a.1)+(b.2-a.2)*(b.2-a.2)) := by
    rw [he]
    unfold dot2 sub2 betweenPt
    grind
  have hle := h.2
  rw [hdot] at hle
  have hn : t*(t-1)≤0 := by
    apply Classical.byContradiction; intro h
    have := Rat.mul_pos (show 0<t*(t-1) by grind) hlen
    grind
  refine ⟨t,?_,?_,he⟩
  · apply Classical.byContradiction; intro h
    have ht : 0< -t := by grind
    have ht' : 0<1-t := by grind
    have := Rat.mul_pos ht ht'
    grind
  · apply Classical.byContradiction; intro h
    have ht : 0<t := by grind
    have ht' : 0<t-1 := by grind
    have := Rat.mul_pos ht ht'
    grind

theorem seg_inter_spec (a b c d p : Q2) (hab : a≠b) (hcd : c≠d) (h : p∈segInter a b c d) :
    OnSegment a b p ∧ OnSegment c d p ∧
      (p=a ∨ p=b ∨ p=c ∨ p=d ∨ det2 (sub2 b a) (sub2 d c)≠0) := by
  unfold segInter at h
  dsimp only at h
  split at h
  next hn =>
    split at h
    next hh =>
      obtain ⟨ht,ht',hs,hs'⟩ := hh
      simp only [List.mem_singleton] at h
      let u := sub2 b a
      let v := sub2 d c
      let w := sub2 c a
      let t := det2 w v/det2 u v
      let s := det2 w u/det2 u v
      change p=add2 a (scale2 t u) at h
      have htq : t*det2 u v=det2 w v := Rat.div_mul_cancel (a:=det2 w v) hn
      have hsq : s*det2 u v=det2 w u := Rat.div_mul_cancel (a:=det2 w u) hn
      have he (n x y : Rat) (hn : n≠0) (h : n*x=n*y) : x=y := by
        have hh : n*(x-y)=0 := by grind
        have := (Rat.mul_eq_zero.mp hh).resolve_left hn
        grind
      refine ⟨⟨t,ht,ht',h⟩,⟨s,hs,hs',?_⟩,Or.inr (Or.inr (Or.inr (Or.inr hn)))⟩
      rw [h]
      apply Prod.ext
      · apply he (det2 u v) _ _ hn
        change det2 u v*(a.1+t*u.1)=det2 u v*(c.1+s*v.1)
        have h1 := congrArg (fun n : Rat => n*u.1) htq
        have h2 := congrArg (fun n : Rat => n*v.1) hsq
        simp only [u,v,w,det2,sub2] at *
        grind
      · apply he (det2 u v) _ _ hn
        change det2 u v*(a.2+t*u.2)=det2 u v*(c.2+s*v.2)
        have h1 := congrArg (fun n : Rat => n*u.2) htq
        have h2 := congrArg (fun n : Rat => n*v.2) hsq
        simp only [u,v,w,det2,sub2] at *
        grind
    next => cases h
  next =>
    split at h
    · cases h
    · obtain ⟨hm,hh⟩ := List.mem_filter.mp h
      simp only [Bool.and_eq_true] at hh
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      exact ⟨inside_seg_spec _ _ _ hab hh.1,inside_seg_spec _ _ _ hcd hh.2,by
        rcases hm with h|h|h|h <;> simp [h]⟩

#print axioms seg_inter_spec
end ConvexUnfolding.SectionK.ExteriorSAT
