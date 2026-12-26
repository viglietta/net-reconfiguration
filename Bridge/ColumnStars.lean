import Bridge.ColumnFaces

namespace Bridge.ColumnStars
open Column ColumnFaces
set_option maxHeartbeats 600000

def Star (flags : List Bool) (v : Nat) (ts : List Triangle) :=
  ∀ f, (f ∈ faces flags ∧ corner f v) ↔ f ∈ ts

def advance (p : Nat × Nat) (s : Bool) : Nat × Nat :=
  (p.2, if s then p.2 + 2 else p.2 + 1)

def prior (pre : List Bool) := (pre.foldl advance (2,3)).1
def next (pre : List Bool) := (pre.foldl advance (2,3)).2

theorem next_eq (pre : List Bool) : next pre = 3 + pre.length + pre.count true := by
  have eq (p : Nat × Nat) : (pre.foldl advance p).2 = p.2 + pre.length + pre.count true := by
    induction pre generalizing p with
    | nil => simp
    | cons s t ih => cases s <;> simp [ih,advance] <;> omega
  exact eq (2,3)

theorem prior_append (pre : List Bool) (s : Bool) : prior (pre ++ [s]) = next pre := by
  simp [prior,next,List.foldl_append,advance]

theorem bounds (pre : List Bool) : 1 < prior pre ∧ prior pre < next pre := by
  have inv (p : Nat × Nat) (lo : 1 < p.1) (lt : p.1 < p.2) :
      1 < (pre.foldl advance p).1 ∧ (pre.foldl advance p).1 < (pre.foldl advance p).2 := by
    induction pre generalizing p with
    | nil => exact ⟨lo,lt⟩
    | cons s t ih =>
      apply ih
      · exact Nat.lt_trans lo lt
      · cases s <;> simp [advance]
  exact inv (2,3) (by decide) (by decide)

private theorem advanced (pre : List Bool) (q : Nat × Nat) : q.2 ≤ (pre.foldl advance q).2 := by
  induction pre generalizing q with
  | nil => exact Nat.le_refl _
  | cons b t ih =>
    exact Nat.le_trans (show q.2 ≤ (advance q b).2 by cases b <;> simp [advance]) (ih _)

private theorem before (pre post : List Bool) (p : Nat × Nat) (lt : p.1 < p.2)
    (f : Triangle) (v : Nat) (hv : (pre.foldl advance p).2 ≤ v) :
    (f ∈ series p.1 p.2 (pre ++ post) ∧ corner f v) ↔
    (f ∈ series (pre.foldl advance p).1 (pre.foldl advance p).2 post ∧ corner f v) := by
  induction pre generalizing p with
  | nil => simp
  | cons s pre ih =>
    rw [List.cons_append,series,List.mem_append,List.foldl_cons]
    have h := ih (advance p s) (by cases s <;> simp [advance]) hv
    have big := Nat.le_trans (advanced pre (advance p s)) hv
    have none : ¬ (f ∈ block p.1 p.2 s ∧ corner f v) := by
      cases s <;> simp [block,advance,corner] at big ⊢ <;> grind only
    rw [← h]
    simp only [advance]
    grind only

private theorem after (t : List Bool) (a b v : Nat)
    (lo : 1 < v) (mid : v < a) (lt : a < b) (f : Triangle) :
    ¬ (f ∈ series a b t ∧ corner f v) := by
  induction t generalizing a b with
  | nil =>
    simp only [series,List.mem_singleton]
    rintro ⟨rfl,h⟩
    simp only [corner] at h
    omega
  | cons s t ih =>
    rw [series,List.mem_append]
    rintro ⟨mem|tail,h⟩
    · cases s <;> simp [block,corner] at mem h <;> grind only
    · exact ih b _ (by omega) (by cases s <;> simp) ⟨tail,h⟩

variable {flags pre tail : List Bool} {a x z y b : Nat}

private theorem strip {post : List Bool} (eq : false :: flags = pre ++ post)
    (ha : prior pre = a) (hx : next pre = x) (f : Triangle) (v : Nat) (hv : x ≤ v) :
    (f ∈ faces flags ∧ corner f v) ↔ (f ∈ series a x post ∧ corner f v) := by
  change (f ∈ series 2 3 (false::flags) ∧ corner f v) ↔ _
  rw [eq,← ha,← hx]
  exact before pre post (2,3) (by decide) f v (Nat.le_trans (Nat.le_of_eq hx) hv)

theorem plain (eq : false :: flags = pre ++ false :: false :: tail)
    (ha : prior pre = a) (hz : next pre = z) (hb : b = z+1) :
    Star flags z [(a,0,z),(z,0,b),(1,z,b),(1,a,z)] := by
  intro f
  have h := bounds pre
  rw [ha,hz] at h
  have stop := after tail b (b+1) z (by omega) (by omega) (by omega) f
  rw [strip eq ha hz f z (by omega),series,series]
  simp only [block,Bool.false_eq_true,ite_false,List.mem_append,List.mem_cons,
    List.not_mem_nil,corner] at stop ⊢
  grind only

theorem terminal (eq : false :: flags = pre ++ [false])
    (ha : prior pre = a) (hz : next pre = z) :
    Star flags z [(a,0,z),(0,1,z),(1,a,z)] := by
  intro f
  rw [strip eq ha hz f z (by omega)]
  simp [series,block,corner]
  grind only

theorem upper (eq : false :: flags = pre ++ false :: true :: tail)
    (ha : prior pre = a) (hx : next pre = x) (hz : z = x+1) (hy : y = z+1) :
    Star flags x [(a,0,x),(x,0,y),(z,x,y),(1,x,z),(1,a,x)] := by
  intro f
  have h := bounds pre
  rw [ha,hx] at h
  have stop := after tail z (z+2) x (by omega) (by omega) (by omega) f
  rw [strip eq ha hx f x (by omega),series,series]
  simp only [block,Bool.false_eq_true,ite_false,ite_true,List.mem_append,List.mem_cons,
    List.not_mem_nil,corner] at stop ⊢
  grind only

theorem lower (eq : false :: flags = pre ++ true :: false :: tail)
    (hx : prior pre = x) (hz : next pre = z) (hy : y = z+1) (hb : b = y+1) :
    Star flags z [(z,x,y),(0,z,y),(z,0,b),(1,z,b),(1,x,z)] := by
  intro f
  have h := bounds pre
  rw [hx,hz] at h
  have stop := after tail b (b+1) z (by omega) (by omega) (by omega) f
  rw [strip eq hx hz f z (by omega),series,series]
  simp only [block,Bool.false_eq_true,ite_false,ite_true,List.mem_append,List.mem_cons,
    List.not_mem_nil,corner] at stop ⊢
  grind only

theorem extra (eq : false :: flags = pre ++ true :: tail)
    (hx : prior pre = x) (hz : next pre = z) (hy : y = z+1) :
    Star flags y [(0,z,y),(z,x,y),(x,0,y)] := by
  intro f
  have h := bounds pre
  rw [hx,hz] at h
  have stop : ¬ (f ∈ series z (z+2) tail ∧ corner f y) := by
    cases tail with
    | nil => simp [series,corner]; grind only
    | cons s t =>
      have no := after t (z+2) (if s then z+4 else z+3) y
        (by omega) (by omega) (by split <;> omega) f
      rw [series]
      cases s <;> simp [block,corner] at no ⊢ <;> grind only
  rw [strip eq hx hz f y (by omega),series]
  simp only [block,ite_true,List.mem_append,List.mem_cons,List.not_mem_nil,corner] at stop ⊢
  grind only

end Bridge.ColumnStars
