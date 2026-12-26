import Bridge.DiskTemplate

namespace Bridge.DiskPairs
open ConvexUnfolding.SectionI.H1Cert
open Bridge.Column FlagEdges

theorem is_corner {t : Triangle} {x : Nat} : x ∈ corners t ↔ corner t x := by
  simp [corners,corner]

theorem pick {i : Nat} (hi : i < 137) :
    tri i ∈ templateFaces ∧ templateFaces.idxOf (tri i) = i := by
  have bound : i < templateFaces.length := hi
  have eq : tri i = templateFaces[i] := by
    rw [tri,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
    rfl
  rw [eq]
  exact ⟨List.getElem_mem _, distinct.idxOf_getElem i bound⟩

theorem recover {f : Triangle} (hf : f ∈ templateFaces) :
    templateFaces.idxOf f < 137 ∧ tri (templateFaces.idxOf f) = f := by
  have h := List.idxOf_lt_length_of_mem hf
  refine ⟨h,?_⟩
  rw [tri,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  exact List.getElem_idxOf h

theorem share {p : Nat × Nat} {x : Nat} (mem : (common p).contains x = true) :
    corner (tri p.1) x ∧ corner (tri p.2) x := by
  have m := List.mem_filter.mp (List.contains_iff_mem.mp mem)
  exact ⟨is_corner.mp m.1,is_corner.mp (List.contains_iff_mem.mp m.2)⟩

theorem row {p : Nat × Nat} (hp : p ∈ pairs) :
    tri p.1 ∈ templateFaces ∧ tri p.2 ∈ templateFaces ∧ tri p.1 ≠ tri p.2 ∧
    templateFaces.idxOf (tri p.1) = p.1 ∧ templateFaces.idxOf (tri p.2) = p.2 ∧
    (side p).1 < (side p).2 ∧ corner (tri p.1) (side p).1 ∧ corner (tri p.1) (side p).2 ∧
    corner (tri p.2) (side p).1 ∧ corner (tri p.2) (side p).2 := by
  have h := List.all_eq_true.mp good _ hp
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨lt,bound,ne⟩,l⟩,r⟩ := h
  obtain ⟨f,fi⟩ := pick (Nat.lt_trans lt bound)
  obtain ⟨g,gi⟩ := pick bound
  have neq : tri p.1 ≠ tri p.2 := fun he =>
    Nat.ne_of_lt lt (fi.symm.trans ((congrArg (fun t => templateFaces.idxOf t) he).trans gi))
  exact ⟨f,g,neq,fi,gi,ne,(share l).1,(share r).1,(share l).2,(share r).2⟩

theorem find {f : Triangle} {x y : Nat} (hf : f ∈ templateFaces)
    (fx : corner f x) (fy : corner f y) (lt : x < y) :
    (y < 3 → f = rim x y) ∧ (¬ y < 3 → (x,y) ∈ pairs.map side) := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp listed _ hf)
    _ (is_corner.mpr fx)) _ (is_corner.mpr fy)
  by_cases b : y < 3
  · simp [lookup,lt,b] at g
    exact ⟨fun _ => g,fun n => (n b).elim⟩
  · simp only [lookup,ite_eq_left lt,ite_eq_right b] at g
    exact ⟨fun n => (b n).elim,fun _ => List.contains_iff_mem.mp g⟩

theorem complete {f g : Triangle} {x y : Nat} (hf : f ∈ templateFaces) (hg : g ∈ templateFaces)
    (diff : f ≠ g) (ne : x ≠ y)
    (fx : corner f x) (fy : corner f y) (gx : corner g x) (gy : corner g y) :
    sorted x y ∈ pairs.map side := by
  have aux {u v : Nat} (lt : u < v) (fu : corner f u) (fv : corner f v)
      (gu : corner g u) (gv : corner g v) : sorted u v ∈ pairs.map side := by
    have a := find hf fu fv lt
    have b := find hg gu gv lt
    rw [sorted_eq lt]
    exact a.2 (fun k => diff ((a.1 k).trans (b.1 k).symm))
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · exact aux lt fx fy gx gy
  · rw [pair_iff.mp (show Hinge.Pair x y y x from .inr ⟨rfl,rfl⟩)]
    exact aux lt fy fx gy gx

theorem identify {f g t u : Triangle} {x y : Nat} (hf : f ∈ templateFaces) (hg : g ∈ templateFaces)
    (ht : t ∈ templateFaces) (hu : u ∈ templateFaces) (diff : f ≠ g) (tu : t ≠ u)
    (ne : x ≠ y) (fx : corner f x) (fy : corner f y) (gx : corner g x) (gy : corner g y)
    (tx : corner t x) (ty : corner t y) (ux : corner u x) (uy : corner u y) :
    Hinge.Pair t u f g := by
  have one := (template_good.2.2 x y f g t ne hf hg ht fx fy gx gy tx ty).resolve_left diff
  have two := (template_good.2.2 x y f g u ne hf hg hu fx fy gx gy ux uy).resolve_left diff
  unfold Hinge.Pair
  grind only

theorem mapped_inj {α β : Type} {xs : List α} {f : α → β} (ok : (xs.map f).Nodup)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (eq : f a = f b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at ok
    rcases List.mem_cons.mp ha with rfl | h
    · rcases List.mem_cons.mp hb with rfl | k
      · rfl
      · exact (ok.1 (List.mem_map.mpr ⟨_,k,eq.symm⟩)).elim
    · rcases List.mem_cons.mp hb with rfl | k
      · exact (ok.1 (List.mem_map.mpr ⟨_,h,eq⟩)).elim
      · exact ih ok.2 h k

end Bridge.DiskPairs
