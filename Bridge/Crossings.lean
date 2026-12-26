import Bridge.HullRows

namespace Bridge.Crossings
abbrev Color := Nat → Bool

def Supported (vs : List Nat) (B : Color) := ∀ v, v ∉ vs → B v = false

def entry (ab : Nat → Nat × Nat) (B : Color) (i : Nat) := xor (B (ab i).1) (B (ab i).2)

def Trivial (ab : Nat → Nat × Nat) (vs es : List Nat) : Prop :=
  ∀ B, Supported vs B → (∀ i ∈ es, B (ab i).1 = B (ab i).2) → ∀ a, B a = false

private def cube : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (cube n).map (false :: ·) ++ (cube n).map (true :: ·)

private theorem count (n : Nat) : (cube n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cube,ih,Nat.pow_succ,Nat.mul_two]

private theorem complete (w : List Bool) (n : Nat) : w ∈ cube n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [cube]
  | succ n ih =>
    cases w with
    | nil => simp [cube]
    | cons a w => cases a <;> simp [cube,ih]

private theorem fresh (n : Nat) : (cube n).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube,List.nodup_append]
    refine ⟨HullRows.map_nodup ih ?_, HullRows.map_nodup ih ?_,?_⟩
    · simp
    · simp
    · intro a ha b hb
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      simp

private def fill : List Nat → List Bool → Color
  | a::xs,b::ys => fun v => if v=a then b else fill xs ys v
  | _,_ => fun _ => false

private theorem inside (xs : List Nat) (w : List Bool) : Supported xs (fill xs w) := by
  intro v hv
  induction xs generalizing w with
  | nil => cases w <;> rfl
  | cons a xs ih =>
    cases w with
    | nil => rfl
    | cons b ys =>
      have n : v ≠ a ∧ v ∉ xs := by simpa using hv
      simp only [fill,n.1,↓reduceIte]
      exact ih ys n.2

private theorem recover {xs : List Nat} (nd : xs.Nodup) (w : List Bool) (h : w.length = xs.length) :
    xs.map (fill xs w) = w := by
  induction xs generalizing w with
  | nil => simp at h; simp [h]
  | cons a xs ih =>
    cases w with
    | nil => simp at h
    | cons b ys =>
      have n := List.nodup_cons.mp nd
      rw [List.map_cons]
      congr 1
      · simp [fill]
      · refine Eq.trans ?_ (ih n.2 ys (by simpa using h))
        apply List.map_congr_left
        intro x hx
        have ne : x ≠ a := fun e => n.1 (e ▸ hx)
        simp [fill,ne]

variable {ab : Nat → Nat × Nat} {vs es : List Nat}

theorem Trivial.unique (ker : Trivial ab vs es) {B D : Color}
    (p : Supported vs B) (q : Supported vs D)
    (eq : ∀ i ∈ es, entry ab B i = entry ab D i) : B = D := by
  have z := ker (fun v => xor (B v) (D v))
    (by intro v h; dsimp only; rw [p v h,q v h]; rfl) (by
      intro i h
      have u := eq i h
      unfold entry at u
      revert u
      cases B (ab i).1 <;> cases B (ab i).2 <;>
        cases D (ab i).1 <;> cases D (ab i).2 <;> decide)
  funext x
  have u := z x
  revert u
  cases B x <;> cases D x <;> decide

private theorem at_index {f g : Color} {xs : List Nat} (h : xs.map f = xs.map g) :
    ∀ i ∈ xs, f i = g i := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.cons.injEq] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | m
    · exact h.1
    · exact ih h.2 _ m

theorem solve (nd : vs.Nodup) (size : vs.length = es.length)
    (ker : Trivial ab vs es) (wanted : Color) :
    ∃ B, Supported vs B ∧ ∀ i ∈ es, entry ab B i = wanted i := by
  let matrix (w : List Bool) := es.map (entry ab (fill vs w))
  have inj : ((cube vs.length).map matrix).Nodup := by
    apply HullRows.map_nodup (fresh _)
    intro a ha b hb eq
    have u := ker.unique (inside vs a) (inside vs b) (at_index eq)
    exact (recover nd _ ((complete _ _).mp ha)).symm.trans
      ((congrArg (List.map · vs) u).trans (recover nd _ ((complete _ _).mp hb)))
  have all : ((cube vs.length).map matrix).Perm (cube es.length) := by
    apply ColumnFaces.exact_of_cover inj
    · intro v hv
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
      exact (complete _ _).mpr (List.length_map ..)
    · rw [List.length_map,count,count,size]
  have hit := all.mem_iff.mpr ((complete (es.map wanted) _).mpr (List.length_map ..))
  obtain ⟨w,_,eq⟩ := List.mem_map.mp hit
  exact ⟨fill vs w,inside _ _,at_index eq⟩
end Bridge.Crossings
