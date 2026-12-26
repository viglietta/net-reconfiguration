module

public import ConvexUnfolding.Nets.TheoremT.ExteriorClassifierDisjoint
public import ConvexUnfolding.Nets.TheoremT.ExteriorClosedBoundary

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Supporting lines of counterclockwise triangles
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionK.ExteriorAtlas

def Supports (s t : Triangle Rat) (u v : Rat) : Prop :=
  ∀ a∈corners3 s, ∀ b∈corners3 t, projection u v a≤projection u v b

theorem projection_closed_le (q : Triangle Rat) (p : Q2) (hp : Closed q p)
    (u v r : Rat) (h : ∀ z∈corners3 q, projection u v z≤r) : projection u v p≤r := by
  obtain ⟨a,b,c,ha,hb,hc,hs,rfl⟩ := hp
  have h1 := Rat.mul_le_mul_of_nonneg_left (h q.a (by simp [corners3])) ha
  have h2 := Rat.mul_le_mul_of_nonneg_left (h q.b (by simp [corners3])) hb
  have h3 := Rat.mul_le_mul_of_nonneg_left (h q.c (by simp [corners3])) hc
  have he : (a+b+c)*r=r := by rw [hs,Rat.one_mul]
  unfold projection combination at *
  grind

theorem projection_closed_ge (q : Triangle Rat) (p : Q2) (hp : Closed q p)
    (u v r : Rat) (h : ∀ z∈corners3 q, r≤projection u v z) : r≤projection u v p := by
  have hn (z : Q2) : projection (-u) (-v) z= -projection u v z := by unfold projection; grind
  have hh := projection_closed_le q p hp (-u) (-v) (-r)
    (fun z hz => by rw [hn]; have := h z hz; grind)
  rw [hn] at hh
  grind

theorem supports_closed (s t : Triangle Rat) (u v : Rat) (h : Supports s t u v)
    (p q : Q2) (hp : Closed s p) (hq : Closed t q) : projection u v p≤projection u v q :=
  projection_closed_le s p hp u v _ (fun a ha => projection_closed_ge t q hq u v _ (h a ha))

theorem projection_parallel (u v : Rat) (hn : u≠0 ∨ v≠0) (a b c d : Q2)
    (h1 : projection u v a=projection u v b) (h2 : projection u v c=projection u v d) :
    det2 (sub2 b a) (sub2 d c)=0 := by
  have he1 : u*det2 (sub2 b a) (sub2 d c)=
      (projection u v b-projection u v a)*(d.2-c.2)-(projection u v d-projection u v c)*(b.2-a.2) := by
    unfold projection det2 sub2; grind
  have he2 : v*det2 (sub2 b a) (sub2 d c)=
      (projection u v d-projection u v c)*(b.1-a.1)-(projection u v b-projection u v a)*(d.1-c.1) := by
    unfold projection det2 sub2; grind
  rw [h1,h2] at he1 he2
  rcases hn with hn|hn
  · exact (Rat.mul_eq_zero.mp (show u*det2 (sub2 b a) (sub2 d c)=0 by grind)).resolve_left hn
  · exact (Rat.mul_eq_zero.mp (show v*det2 (sub2 b a) (sub2 d c)=0 by grind)).resolve_left hn

theorem interior_extreme (s : Triangle Rat) (p : Q2) (hp : Interior s p) (u v : Rat)
    (h : ∀z∈corners3 s, projection u v z≤projection u v p) :
    ∀z∈corners3 s, projection u v z=projection u v p := by
  obtain ⟨a,b,c,ha,hb,hc,hs,he⟩ := hp
  let L := projection u v
  have h1 := h s.a (by simp [corners3])
  have h2 := h s.b (by simp [corners3])
  have h3 := h s.c (by simp [corners3])
  have hcomb : a*(L p-L s.a)+b*(L p-L s.b)+c*(L p-L s.c)=0 := by
    have hsum : (a+b+c)*L p=L p := by rw [hs,Rat.one_mul]
    have hp' : L p=a*L s.a+b*L s.b+c*L s.c := by rw [he]; unfold L projection combination; grind
    grind
  have p1 := Rat.mul_nonneg (Rat.le_of_lt ha) (show 0≤L p-L s.a by change 0≤projection u v p-projection u v s.a; grind)
  have p2 := Rat.mul_nonneg (Rat.le_of_lt hb) (show 0≤L p-L s.b by change 0≤projection u v p-projection u v s.b; grind)
  have p3 := Rat.mul_nonneg (Rat.le_of_lt hc) (show 0≤L p-L s.c by change 0≤projection u v p-projection u v s.c; grind)
  have close (a x : Rat) (ha : 0<a) (he : a*(L p-x)=0) : x=L p := by
    have := (Rat.mul_eq_zero.mp he).resolve_left (Rat.ne_of_gt ha)
    grind
  intro z hz
  simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl
  · exact close a _ ha (by grind)
  · exact close b _ hb (by grind)
  · exact close c _ hc (by grind)

theorem support_left_boundary (s t : Triangle Rat) (hs : Counterclockwise s)
    (u v : Rat) (hn : u≠0 ∨ v≠0) (h : Supports s t u v)
    (p : Q2) (hp : Closed t p) : ¬Interior s p := by
  intro hi
  have he := interior_extreme s p hi u v (fun z hz => projection_closed_ge t p hp u v _ (h z hz))
  have ha := he s.a (by simp [corners3])
  have hb := he s.b (by simp [corners3])
  have hc := he s.c (by simp [corners3])
  have hz := projection_parallel u v hn s.a s.b s.a s.c (ha.trans hb.symm) (ha.trans hc.symm)
  change orient s.a s.b s.c=0 at hz
  exact (Rat.ne_of_gt hs) hz

theorem support_reverse (s t : Triangle Rat) (u v : Rat) (h : Supports s t u v) :
    Supports t s (-u) (-v) := by
  intro a ha b hb
  have hh := h b hb a ha
  unfold projection at *
  grind

theorem closed_corner (s : Triangle Rat) (a : Q2) (ha : a∈corners3 s) : Closed s a := by
  simp only [corners3,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact ⟨1,0,0,by decide,by decide,by decide,by grind,by apply Prod.ext <;> unfold combination <;> grind⟩
  · exact ⟨0,1,0,by decide,by decide,by decide,by grind,by apply Prod.ext <;> unfold combination <;> grind⟩
  · exact ⟨0,0,1,by decide,by decide,by decide,by grind,by apply Prod.ext <;> unfold combination <;> grind⟩

theorem supported_vertex_common (s t : Triangle Rat) (ht : Counterclockwise t)
    (u v : Rat) (hn : u≠0 ∨ v≠0) (h : Supports s t u v) (hT : NoProperVertex s t)
    (p : Q2) (hp : p∈corners3 s) (hq : Closed t p) : p∈corners3 t :=
  boundary_vertex_common s t hT p hp hq (support_left_boundary t s ht _ _ (by grind)
    (support_reverse s t u v h) p (closed_corner _ _ hp))

#print axioms support_left_boundary
end ConvexUnfolding.SectionK.ExteriorSAT
