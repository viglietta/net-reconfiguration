import Bridge.HullInterior

namespace Bridge.HullLinks
open Column ColumnFaces HullRows RegisteredPatch
open ConvexUnfolding BinaryTarget SectionI Val
open HullLabels
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000

variable {fs : List Bool} {a z : Nat}

private def Path (fs : List Bool) (r a b s n : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ (∀ v ∈ xs, s ≤ v ∧ v < n) ∧ ChainR (Here fs r) (a :: (xs ++ [b]))

private theorem extend {r b n : Nat} {xs : List Nat}
    (step : Here fs r a z) (rest : Path fs r z b (z+1) n xs) (lt : z < n) :
    Path fs r a b z n (z::xs) := by
  obtain ⟨nd,range,chain⟩ := rest
  refine ⟨List.nodup_cons.mpr ⟨fun h => (Nat.lt_irrefl z) (range _ h).1,nd⟩,?_,step,chain⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl|h
  · exact ⟨Nat.le_refl _,lt⟩
  · have := range v h
    omega

private theorem extend_split {n : Nat} {xs : List Nat}
    (step : Here fs 0 a (z+1)) (turn : Here fs 0 (z+1) z)
    (rest : Path fs 0 z 1 (z+2) n xs) (lt : z+1 < n) :
    Path fs 0 a 1 z n ((z+1)::z::xs) := by
  obtain ⟨nd,range,chain⟩ := rest
  have no : z ∉ xs := fun h => by have := range _ h; omega
  have skip : z+1 ∉ xs := fun h => by have := range _ h; omega
  refine ⟨by simp [nd,no,skip],?_,step,turn,chain⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl|h
  · omega
  · rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := range v h
      omega

private theorem tails (tail : List Bool) (sub : series a z tail ⊆ faces fs) :
    let n := z + tail.length + tail.count true
    (∃ xs, Path fs 0 a 1 z n xs ∧ (tail ≠ [] → xs ≠ [])) ∧
    (∃ ys, Path fs 1 a 0 z n ys ∧ (tail ≠ [] → ys ≠ [])) := by
  induction tail generalizing a z with
  | nil =>
    have last : (0,1,a) ∈ faces fs := sub (List.mem_cons_self ..)
    exact ⟨⟨[],⟨.nil,by simp,local_face last (by simp [Perm3]),trivial⟩,by simp⟩,
      ⟨[],⟨.nil,by simp,local_face last (by simp [Perm3]),trivial⟩,by simp⟩⟩
  | cons s tail ih =>
    obtain ⟨⟨xs,left,_⟩,⟨ys,right,_⟩⟩ := ih (a := z) (z := if s then z+2 else z+1)
      (fun _ h => sub (List.mem_append.mpr (.inr h)))
    have hit : (1,a,z) ∈ faces fs := sub (by cases s <;> simp [series,block])
    have step : Here fs 1 a z := local_face hit (by simp [Perm3])
    cases s with
    | false =>
      have l : (a,0,z) ∈ faces fs := sub (by simp [series,block])
      have start : Here fs 0 a z := local_face l (by simp [Perm3])
      simp only [Bool.false_eq_true,ite_false] at left right
      let n := z+1+tail.length+tail.count true
      have e : z + (false :: tail).length + (false :: tail).count true = n := by
        simp [n]; omega
      dsimp only
      rw [e]
      exact ⟨⟨_,extend start left (by omega),by simp⟩,⟨_,extend step right (by omega),by simp⟩⟩
    | true =>
      have l : (a,0,z+1) ∈ faces fs := sub (by simp [series,block])
      have m : (0,z,z+1) ∈ faces fs := sub (by simp [series,block])
      have start : Here fs 0 a (z+1) := local_face l (by simp [Perm3])
      have turn : Here fs 0 (z+1) z := local_face m (by simp [Perm3])
      simp only [ite_true] at left right
      let n := z+2+tail.length+tail.count true
      have e : z + (true :: tail).length + (true :: tail).count true = n := by
        simp [n]; omega
      dsimp only
      rw [e]
      have shorter : Path fs 1 z 0 (z+1) n ys := by
        refine ⟨right.1,?_,right.2.2⟩
        intro v hv
        have h := right.2.1 v hv
        exact ⟨by omega,h.2⟩
      exact ⟨⟨_,extend_split start turn left (by omega),by simp⟩,
        ⟨_,extend step shorter (by unfold n; omega),by simp⟩⟩

theorem root_tails (fs : List Bool) (r : Nat) (hr : r ≤ 2) :
    ∃ xs, xs ≠ [] ∧ xs.Nodup ∧ (∀ v ∈ xs, 3 ≤ v ∧ v < ColumnFaces.number fs + 3) ∧
      ChainR (Here fs r) ((if r = 2 then 1 else 2) :: (xs ++ [if r = 0 then 1 else 0])) := by
  obtain ⟨⟨xs,left,nx⟩,⟨ys,right,ny⟩⟩ := tails (fs := fs) (a := 2) (z := 3)
    (false::fs) (fun _ h => h)
  have len : 3 + (false :: fs).length + (false :: fs).count true = ColumnFaces.number fs + 3 :=
    by simp [ColumnFaces.number]; omega
  rw [len] at left right
  have cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact ⟨xs,nx (by simp),left⟩
  · exact ⟨ys,ny (by simp),right⟩
  · have a : (1,2,3) ∈ faces fs := by simp [faces]
    have b : (2,0,3) ∈ faces fs := by simp [faces]
    refine ⟨[3],by simp,by simp,by simp [ColumnFaces.number]; omega,?_⟩
    exact ⟨local_face a (by simp [Perm3]),local_face b (by simp [Perm3]),trivial⟩

end Bridge.HullLinks
