module

public import ConvexUnfolding.Nets.Exterior.CrossAssembly
public import ConvexUnfolding.Nets.Fibers.FwdTri

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Flat disjoint classifier results separate entire closed faces
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorSAT

open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.FwdT

theorem fold_min_bounds (l : List Rat) (r : Rat) :
    l.foldl min r≤r ∧ ∀ z∈l, l.foldl min r≤z := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1,h2⟩ := ih (min r a)
    have hr : min r a≤r ∧ min r a≤a := by rw [Rat.min_def]; split <;> grind
    refine ⟨Rat.le_trans h1 hr.1,?_⟩
    intro z h
    rcases List.mem_cons.mp h with rfl|h
    · exact Rat.le_trans h1 hr.2
    · exact h2 z h

theorem fold_max_bounds (l : List Rat) (r : Rat) :
    r≤l.foldl max r ∧ ∀ z∈l, z≤l.foldl max r := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1,h2⟩ := ih (max r a)
    have hr : r≤max r a ∧ a≤max r a := by rw [Rat.max_def]; split <;> grind
    refine ⟨Rat.le_trans hr.1 h1,?_⟩
    intro z h
    rcases List.mem_cons.mp h with rfl|h
    · exact Rat.le_trans hr.2 h1
    · exact h2 z h

def projection (u v : Rat) (p : Q2) := u*p.1+v*p.2

theorem projection_below (q : Triangle Rat) (p : Q2) (hp : Closed q p)
    (u v r : Rat) (h : ∀ z∈corners3 q, projection u v z<r) : projection u v p<r := by
  obtain ⟨a,b,c,ha,hb,hc,hs,rfl⟩ := hp
  have hA : 0<r-projection u v q.a := by have := h q.a (by simp [corners3]); grind
  have hB : 0<r-projection u v q.b := by have := h q.b (by simp [corners3]); grind
  have hC : 0<r-projection u v q.c := by have := h q.c (by simp [corners3]); grind
  have hh := pos_comb a b c 0 _ _ _ 0 ha hb hc (by decide) (by grind)
    (Or.inr hA) (Or.inr hB) (Or.inr hC) (Or.inl rfl)
  have he : a*(r-projection u v q.a)+b*(r-projection u v q.b)+c*(r-projection u v q.c)=
      r-projection u v (combination q a b c) := by
    have hsum : (a+b+c)*r=r := by rw [hs,Rat.one_mul]
    unfold projection combination
    grind
  grind

theorem projection_excludes (s t : Triangle Rat) (u v : Rat)
    (h : ∀ a∈corners3 s, ∀ b∈corners3 t, projection u v a<projection u v b)
    (p : Q2) (hp : Closed s p) (hq : Closed t p) : False := by
  have hh (b : Q2) (hb : b∈corners3 t) : projection u v p<projection u v b :=
    projection_below s p hp u v _ (fun a ha => h a ha b hb)
  have hn (z : Q2) : projection (-u) (-v) z= -projection u v z := by unfold projection; grind
  have h' := projection_below t p hq (-u) (-v) (-projection u v p)
    (fun b hb => by rw [hn]; have := hh b hb; grind)
  rw [hn] at h'
  grind

theorem box_excludes (s t : Triangle Rat) (u v : Rat)
    (h : 0<max (minL ((corners3 t).map (projection u v))-maxL ((corners3 s).map (projection u v)))
      (minL ((corners3 s).map (projection u v))-maxL ((corners3 t).map (projection u v))))
    (p : Q2) (hp : Closed s p) (hq : Closed t p) : False := by
  have lt (s t : Triangle Rat) (h : 0<minL ((corners3 t).map (projection u v))-maxL ((corners3 s).map (projection u v))) :
      ∀ a∈corners3 s, ∀ b∈corners3 t, projection u v a<projection u v b := by
    intro a ha b hb
    have hl := (fold_min_bounds ((corners3 t).map (projection u v)) (((corners3 t).map (projection u v)).headD 0)).2
      _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
    have hr := (fold_max_bounds ((corners3 s).map (projection u v)) (((corners3 s).map (projection u v)).headD 0)).2
      _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
    unfold minL maxL at h
    grind
  rw [Rat.max_def] at h
  split at h <;>
    first | exact projection_excludes t s u v (lt t s h) p hq hp
          | exact projection_excludes s t u v (lt s t h) p hp hq

theorem classifier_disjoint_closed (s t : Triangle Rat)
    (h : classifyPair (corners3 s) (corners3 t)=.disjoint)
    (p : Q2) (hp : Closed s p) (hq : Closed t p) : False := by
  unfold classifyPair at h
  dsimp only at h
  split at h
  next hb =>
    rcases hb with h|h
    · apply box_excludes s t 1 0 _ p hp hq
      have he : projection 1 0=Prod.fst := by funext z; unfold projection; grind
      rwa [he]
    · apply box_excludes s t 0 1 _ p hp hq
      have he : projection 0 1=Prod.snd := by funext z; unfold projection; grind
      rwa [he]
  next =>
    split at h
    next ha =>
      obtain ⟨c,hm,hp'⟩ := List.any_eq_true.mp ha
      obtain ⟨L,_,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨k,_,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨sg,_,rfl⟩ := List.mem_map.mp hm
      let e := sub2 (L.getD ((k+1)%3) (0,0)) (L.getD k (0,0))
      let l := (corners3 s).flatMap (fun a => (corners3 t).map (fun b => sg*det2 e (sub2 b a)))
      have hmin : 0<minL l := of_decide_eq_true hp'
      apply projection_excludes s t (-sg*e.2) (sg*e.1) _ p hp hq
      intro a ha b hb
      have hin : sg*det2 e (sub2 b a)∈l := List.mem_flatMap.mpr
        ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
      have hle : minL l≤sg*det2 e (sub2 b a) := (fold_min_bounds l (l.headD 0)).2 _ hin
      have hh : 0<sg*det2 e (sub2 b a) := by grind
      unfold projection det2 sub2 at *
      grind
    next =>
      repeat' split at h
      all_goals cases h

#print axioms classifier_disjoint_closed
end ConvexUnfolding.SectionK.ExteriorSAT
