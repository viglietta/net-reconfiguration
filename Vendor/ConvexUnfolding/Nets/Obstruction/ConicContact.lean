module

public import ConvexUnfolding.Nets.Obstruction.VertexPairs

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Passing exact apex contact to smaller angular sectors

A common positive shrinking factor puts a point of two angular sectors
in both finite triangles. Thus apex-only closed triangle contact is
equivalent to apex-only intersection of the corresponding full cones.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.ConicContact

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.Strong
open FanOrder (vsub comb)

def InCone (o a b p : Point Rat) : Prop :=
  ∃ u v : Rat, 0≤u ∧ 0≤v ∧ vsub p o=comb u v (vsub a o) (vsub b o)

private def scaled (o p : Point Rat) (k : Rat) : Point Rat :=
  (o.1+k*(p.1-o.1),o.2+k*(p.2-o.2))

private theorem shrink_into (o a b p : Point Rat) (k u v : Rat)
    (hk : 0≤k) (hu : 0≤u) (hv : 0≤v) (hs : k*(u+v)≤1)
    (hp : vsub p o=comb u v (vsub a o) (vsub b o)) :
    Closed (⟨o,a,b⟩ : Triangle Rat) (scaled o p k) := by
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  refine ⟨1-k*(u+v),k*u,k*v,by grind,Rat.mul_nonneg hk hu,Rat.mul_nonneg hk hv,by grind,?_⟩
  unfold scaled combination
  simp only [vsub,comb] at hx hy
  apply Prod.ext <;> dsimp only <;> grind

/-- Contact with only corner zero marked excludes every nonzero
intersection of the two complete angular sectors. -/
theorem common_apex (o a b c d : Point Rat)
    (h : ClosedContact.ContactGlued (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ (fun k => decide (k=0)))
    (p : Point Rat) (hs : InCone o a b p) (ht : InCone o c d p) : p=o := by
  obtain ⟨u,v,hu,hv,ep⟩ := hs
  obtain ⟨w,x,hw,hx,eq⟩ := ht
  let den := 1+u+v+w+x
  have hd : 0<den := by unfold den; grind
  let k := den⁻¹
  have hk : 0<k := Rat.inv_pos.mpr hd
  have ek : den*k=1 := Rat.mul_inv_cancel _ (by grind)
  have hs' : k*(u+v)≤1 := by
    have := Rat.mul_nonneg (Rat.le_of_lt hk) (show 0≤den-u-v by unfold den; grind)
    grind
  have ht' : k*(w+x)≤1 := by
    have := Rat.mul_nonneg (Rat.le_of_lt hk) (show 0≤den-w-x by unfold den; grind)
    grind
  have hc := h (scaled o p k) (shrink_into _ _ _ _ _ _ _ (Rat.le_of_lt hk) hu hv hs' ep)
    (shrink_into _ _ _ _ _ _ _ (Rat.le_of_lt hk) hw hx ht' eq)
  obtain ⟨α,β,γ,_,_,_,hm,he,_,hb,hg⟩ := (Restrict.inHull_iff3 _ _ _ _ _).mp hc
  have eb := hb (by decide)
  have eg := hg (by decide)
  have eα : α=1 := by grind
  have ex := congrArg Prod.fst he
  have ey := congrArg Prod.snd he
  simp only [scaled,eb,eg,eα] at ex ey
  apply Prod.ext
  · have hz : k*(p.1-o.1)=0 := by grind
    have h0 := (Rat.mul_eq_zero.mp hz).resolve_left (by grind)
    grind
  · have hz : k*(p.2-o.2)=0 := by grind
    have h0 := (Rat.mul_eq_zero.mp hz).resolve_left (by grind)
    grind

/-- Replacing an outer ray by a ray inside its own sector preserves
the entire cone inclusion. Both barycentric coefficients may be zero. -/
theorem extend_first (o a b e p : Point Rat) (ha : InCone o e b a) (hp : InCone o a b p) :
    InCone o e b p := by
  obtain ⟨u,v,hu,hv,ha⟩ := ha
  obtain ⟨r,s,hr,hs,hp⟩ := hp
  refine ⟨r*u,r*v+s,Rat.mul_nonneg hr hu,Rat.add_nonneg (Rat.mul_nonneg hr hv) hs,?_⟩
  rw [hp,ha]
  unfold comb
  apply Prod.ext <;> dsimp only <;> grind

theorem cone_swap (o a b p : Point Rat) (hp : InCone o a b p) : InCone o b a p := by
  obtain ⟨u,v,hu,hv,h⟩ := hp
  refine ⟨v,u,hv,hu,?_⟩
  rw [h]
  unfold comb
  apply Prod.ext <;> dsimp only <;> grind

/-- Terminal sectors obtained by restricting the outer rays of a
known fan inherit both required contact conclusions. -/
theorem restrict_sectors (o a b c d e f : Point Rat)
    (hbase : ClosedContact.ContactGlued (⟨o,e,b⟩ : Triangle Rat) ⟨o,c,f⟩ (fun k => decide (k=0)))
    (ha : InCone o e b a) (hd : InCone o f c d) (hnd : orient o a b≠0)
    (mark : Fin 3 → Bool) (hm : mark 0=true) :
    InteriorsDisjoint (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ ∧
      ClosedContact.ContactGlued (⟨o,a,b⟩ : Triangle Rat) ⟨o,c,d⟩ mark := by
  have hp (p : Point Rat) (hs : Closed (⟨o,a,b⟩ : Triangle Rat) p) (ht : Closed (⟨o,c,d⟩ : Triangle Rat) p) : p=o :=
    common_apex _ _ _ _ _ hbase p (extend_first _ _ _ _ _ ha (FanOrder.closed_comb _ _ _ _ hs))
      (cone_swap _ _ _ _ (extend_first _ _ _ _ _ hd (cone_swap _ _ _ _ (FanOrder.closed_comb _ _ _ _ ht))))
  constructor
  · intro p ⟨hs,ht⟩
    have he := hp p (interior_closed _ _ hs) (interior_closed _ _ ht)
    obtain ⟨α,β,γ,hα,hβ,hγ,hs,hp'⟩ := hs
    have hv := orient_ab_combination (⟨o,a,b⟩ : Triangle Rat) α β γ hs
    rw [←hp',he] at hv
    have hz : γ*orient o a b=0 := by
      have e : orient o a o=0 := by unfold orient; grind
      change orient o a o=γ*orient o a b at hv
      grind
    exact hnd ((Rat.mul_eq_zero.mp hz).resolve_left (by grind))
  · intro p hs ht
    rw [hp p hs ht]
    exact StrictCert.inHull_corner _ mark 0 hm

end ConvexUnfolding.SectionJ.ConicContact

#print axioms ConvexUnfolding.SectionJ.ConicContact.restrict_sectors
