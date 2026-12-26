import Bridge.DetourLower
namespace Bridge.Detour
open SingleCut Leaf
variable {n : Nat} {x y : State n}

def raise (x : State n) (i : Fin n) : State n :=
  fun v => if v = A i ∨ v = B i then true else x v

def half (x : State n) (i : Fin n) : State n :=
  fun v => if v = B i then true else x v

def target (x : State n) (k : Nat) : State n :=
  fun v => if k ≠ 0 ∧ (v.val+1=k ∨ v.val+1=n+k) then true else x v

theorem closed_raise (hx : Closed x) (i : Fin n) : Closed (raise x i) := by
  intro j
  simp [raise,hx j]

theorem succ (i : Fin n) : target x (i.val+1) = raise x i := by
  funext v
  simp only [target,raise,A,B,Fin.ext_iff]
  split <;> split <;> first | rfl | omega

theorem target_closed (i : Fin n) (hx : Closed x) : Closed (target x i.val) := by
  by_cases e : i.val = 0
  · rw [e,show target x 0 = x by funext v; simp [target]]
    exact hx
  let j : Fin n := ⟨i.val-1,by omega⟩
  have h : i.val = j.val + 1 := by dsimp [j]; omega
  rw [h,succ]
  exact closed_raise hx _

theorem target_ready (i : Fin n) (ho : Off x i.val) : Ready (target x i.val) i := by
  intro j h
  obtain ⟨a,b⟩ := ho j h
  simp only [target,a,b]
  simp only [A,B]
  by_cases e : j.val+1=i.val <;> simp [e] <;> grind

theorem target_off (i : Fin n) (ho : Off x (i.val+1)) :
    target x i.val (A i) = false ∧ target x i.val (B i) = false := by
  obtain ⟨a,b⟩ := ho i (by omega)
  simp only [target,a,b]
  simp only [A,B]
  constructor <;> apply ite_eq_right <;> omega

theorem commute (i : Fin n) : target (raise x i) i.val = raise (target x i.val) i := by
  funext v
  simp only [target,raise]
  split <;> split <;> rfl

theorem two (i : Fin n) (hx : Closed x) (hy : Ready x i)
    (ha : x (A i) = false) (hb : x (B i) = false) : Path (R n) x (raise x i) 2 := by
  have mid : Legal (half x i) := by
    intro j
    by_cases e : j = i
    · subst j
      constructor
      · simp [half]
      · intro _ _ k h
        simpa [half,show k ≠ i by omega] using hy k h
    · simp [half,e,hx j]
      grind
  refine Walk.step (b:=half x i) ⟨ok hx,mid,B i,by simp [half,hb],?_⟩
    (.single ⟨mid,ok (closed_raise hx _),A i,by simp [half,raise,ha],?_⟩)
  · intro j ne; simp [half,ne]
  · intro j ne; simp [half,raise,ne]

theorem build (k : Nat) (le : k ≤ n) (hx : Closed x) (ho : Off x k) :
    ∃ s, Path (R n) x (target x k) s ∧ s+2 = 2*2^k := by
  induction k generalizing x with
  | zero =>
    have eq : target x 0 = x := by funext v; simp [target]
    rw [eq]
    exact ⟨0,.refl _,rfl⟩
  | succ k ih =>
    let i : Fin n := ⟨k,by omega⟩
    have vi : i.val = k := rfl
    have below : Off x k := fun j h => ho j (by omega)
    have below' : Off (raise x i) k := by
      intro j h
      simpa [raise,show j ≠ i by omega] using below j h
    obtain ⟨s,p,hs⟩ := ih (by omega) hx below
    obtain ⟨t,q,ht⟩ := ih (by omega) (closed_raise hx i) below'
    have f := target_off i ho
    have step := two i (target_closed i hx) (target_ready i below) f.1 f.2
    rw [← vi,commute] at q
    rw [← vi,succ]
    refine ⟨_,p.trans (step.trans (rev q)),?_⟩
    rw [Nat.pow_succ,vi]
    omega

theorem top (i : Fin n) (hx : Closed x) (ho : Off x (i.val+1)) :
    ∃ y, Path (R n) x y (2^(i.val+1)) ∧ y (A i) = true := by
  have below : Off x i.val := fun j h => ho j (by omega)
  obtain ⟨s,p,hs⟩ := build _ (Nat.le_of_lt i.isLt) hx below
  have f := target_off i ho
  have step := two i (target_closed i hx) (target_ready i below) f.1 f.2
  rw [Nat.pow_succ,Nat.mul_comm,←hs]
  exact ⟨_,p.trans step,by simp [raise]⟩

end Bridge.Detour
