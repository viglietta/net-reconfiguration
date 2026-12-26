import Bridge.ChainUpper

namespace Bridge.Chain.Cuts.FanPath
open ConvexUnfolding SectionI.Fib SectionI.Fib.Hol
open Patch ColumnFaces

def via (R : Nat → Nat → Prop) : Nat → List Nat → Nat → Prop
  | x, [], y => R x y
  | x, z::zs, y => R x z ∧ via R z zs y

variable {R S : Nat → Nat → Prop} {x y z w c : Nat} {xs ys : List Nat}

theorem join (a : via R x xs y) (b : via R y ys z) : via R x (xs ++ y :: ys) z := by
  induction xs generalizing x with
  | nil => exact ⟨a,b⟩
  | cons t ts ih => exact ⟨a.1,ih a.2⟩

theorem map (h : via R x xs y) (f : Nat → Nat)
    (step : ∀ a b, R a b → S (f a) (f b)) : via S (f x) (xs.map f) (f y) := by
  induction xs generalizing x with
  | nil => exact step x y h
  | cons t ts ih => exact ⟨step _ _ h.1,ih h.2⟩

theorem changeRel (h : via R x xs y)
    (step : ∀ a b, R a b → S a b) : via S x xs y := by
  simpa only [List.map_id,id_eq] using map h id step

theorem next (h : via R x xs y) (m : w ∈ xs) : ∃ a, R w a := by
  induction xs generalizing x with
  | nil => contradiction
  | cons t ts ih =>
    rcases List.mem_cons.mp m with rfl|k
    · cases ts with
      | nil => exact ⟨y,h.2⟩
      | cons u us => exact ⟨u,h.2.1⟩
    · exact ih h.2 k

theorem cycle (ℓ : Nat → Nat → Nat) (c : Nat)
    (h : via (fun a b => ℓ b c = ℓ c a) x xs x) : Cyclic ℓ c (x :: xs) := by
  have run (t : List Nat) (u : Nat) (a : via (fun i j => ℓ j c = ℓ c i) u t x) :
      ST.Ch (fun i j => ℓ j c = ℓ c i) (u :: t) ∧ ℓ x c = ℓ c (ST.lastOr t u) := by
    induction t generalizing u with
    | nil => exact ⟨trivial,a⟩
    | cons v vs ih =>
      obtain ⟨r,e⟩ := ih v a.2
      exact ⟨⟨a.1,r⟩,e⟩
  exact ST.cyc_of_ch _ _ _ _ (run _ _ h).1 (run _ _ h).2

def arc (flags : List Bool) (c a b : Nat) :=
  ∃ t ∈ faces flags, dart t c a ∧ dart t b c

def down (z : Nat) : List Bool → List Nat
  | [] => []
  | b::bs => down (if b then z+2 else z+1) bs ++ if b then [z,z+1] else [z]

def up (z : Nat) : List Bool → List Nat
  | [] => []
  | b::bs => z :: up (if b then z+2 else z+1) bs

def source (flags : List Bool) (c : Nat) : List Nat :=
  if c = 0 then down 4 flags ++ [3] else if c = 1 then 3 :: up 4 flags else [3]

def start (c : Nat) := if c = 0 then 1 else if c = 1 then 2 else 0
def finish (c : Nat) := if c = 0 then 2 else if c = 1 then 0 else 1

private theorem series_path (flags bs : List Bool) (last z : Nat)
    (sub : series last z bs ⊆ faces flags) :
    via (arc flags 0) 1 (down z bs) last ∧ via (arc flags 1) last (up z bs) 0 := by
  induction bs generalizing last z with
  | nil =>
    have h := sub (show (0,1,last) ∈ series last z [] from List.mem_cons_self)
    exact ⟨⟨_,h,.inl ⟨rfl,rfl⟩,.inr (.inr ⟨rfl,rfl⟩)⟩,
      ⟨_,h,.inr (.inl ⟨rfl,rfl⟩),.inl ⟨rfl,rfl⟩⟩⟩
  | cons b bs ih =>
    rw [series] at sub
    have head (f : Column.Triangle) (hf : f ∈ block last z b) : f ∈ faces flags :=
      sub (List.mem_append_left _ hf)
    obtain ⟨left,right⟩ := ih z (if b then z+2 else z+1)
      (fun _ ht => sub (List.mem_append_right _ ht))
    have r : arc flags 1 last z :=
      ⟨(1,last,z),head _ (by cases b <;> simp [block]),.inl ⟨rfl,rfl⟩,.inr (.inr ⟨rfl,rfl⟩)⟩
    refine ⟨?_,⟨r,right⟩⟩
    cases b
    · have l : arc flags 0 z last :=
        ⟨(last,0,z),head _ (by simp [block]),.inr (.inl ⟨rfl,rfl⟩),.inl ⟨rfl,rfl⟩⟩
      exact join left (ys:=[]) l
    · have a : arc flags 0 z (z+1) :=
        ⟨(0,z,z+1),head _ (by simp [block]),.inl ⟨rfl,rfl⟩,.inr (.inr ⟨rfl,rfl⟩)⟩
      have b : arc flags 0 (z+1) last :=
        ⟨(last,0,z+1),head _ (by simp [block]),.inr (.inl ⟨rfl,rfl⟩),.inl ⟨rfl,rfl⟩⟩
      exact join left (ys:=[z+1]) ⟨a,b⟩

theorem run (flags : List Bool) (hc : c < 3) :
    via (arc flags c) (start c) (source flags c) (finish c) := by
  have a : (1,2,3) ∈ faces flags := by simp [faces]
  have b : (2,0,3) ∈ faces flags := by simp [faces]
  obtain ⟨l,r⟩ := series_path flags flags 3 4 (List.subset_append_right _ _)
  have cs : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases cs with rfl|rfl|rfl
  · exact join l (ys:=[]) ⟨_,b,.inr (.inl ⟨rfl,rfl⟩),.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨_,a,.inl ⟨rfl,rfl⟩,.inr (.inr ⟨rfl,rfl⟩)⟩,r⟩
  · exact ⟨⟨_,b,.inl ⟨rfl,rfl⟩,.inr (.inr ⟨rfl,rfl⟩)⟩,
      ⟨_,a,.inr (.inl ⟨rfl,rfl⟩),.inl ⟨rfl,rfl⟩⟩⟩

theorem through (flags : List Bool) (num : Column.Triangle → Nat)
    (fallback : Nat → Nat → Nat) (hc : c < 3) :
    let ℓ := lookup flags num fallback
    via (fun a b => ℓ b c = ℓ c a) (start c) (source flags c) (finish c) := by
  intro ℓ
  apply changeRel (run flags hc)
  rintro a b ⟨t,ht,p,q⟩
  exact (lookup_face flags num fallback t ht _ _ q).trans
    (lookup_face flags num fallback t ht _ _ p).symm

end Bridge.Chain.Cuts.FanPath
