import Bridge.LeafMarkLower

namespace Bridge.Leaf
open SingleCut SingleCut.Marked
variable {ι : Type} [DecidableEq ι] {F : CNF ι} {m : Lit ι}
    {d : Problem (Sum ι Bool)} {x y : ι → Bool} {n : Nat}

theorem reverse_flips {α : Type} {d : Problem α} {x y : α → Bool} (p : Flips d x y n) :
    Flips d y x n := by
  refine p.reverse ?_ ?_
  · rintro a b ⟨ha,hb,i,diff,same⟩
    exact ⟨hb,ha,i,diff.symm,fun j hj => (same j hj).symm⟩
  · intro a b
    unfold cost hamming
    congr 2
    funext j
    cases d.switches a j <;> cases d.switches b j <;> rfl

private theorem rest_one (gateEq : d.cnf = gate F m)
    (e : Flip (models F) x y) (t : Bool) :
    Flips d (pack x t t) (pack y t t) (price F x y + toll (x m.1) (y m.1)) := by
  obtain ⟨a,b,i,diff,same⟩ := e
  have hx : models d.cnf (pack x t t) := by rw [gateEq, models_gate,resting]; exact a
  have hy : models d.cnf (pack y t t) := by rw [gateEq, models_gate,resting]; exact b
  have ne : pack x t t (.inl i) ≠ pack y t t (.inl i) := diff
  have h : ∀ j, j ≠ .inl i → pack x t t j = pack y t t j := by
    rintro (j|j) hj
    · exact same j (by simpa using hj)
    · cases j <;> rfl
  have costEq : cost d (pack x t t) (pack y t t) = price F x y + toll (x m.1) (y m.1) := by
    rw [cost_eq_charge d hx hy ne h, gateEq, gate_charge_old, price_flip diff same]
    by_cases eq : i = m.1
    · subst i; simp [toll,diff]
    · simp [eq,toll,same _ (Ne.symm eq)]
  rw [← costEq]
  exact .single ⟨hx,hy,_,ne,h⟩

private theorem first_hit (gateEq : d.cnf = gate F m)
    (p : Original F x y n) (start : x m.1 ≠ m.2) (hit : y m.1 = m.2) :
    ∃ z k, models F z ∧ z m.1 = m.2 ∧ k ≤ n + 1 ∧
      ∀ t, Flips d (pack x t t) (pack z t t) k := by
  induction p with
  | refl => exact (start hit).elim
  | @step u v w l e _ ih =>
    by_cases here : v m.1 = m.2
    · refine ⟨v,price F u v + 1, e.2.1, here,by omega,?_⟩
      intro t
      simpa [toll,here,start] using rest_one gateEq e t
    · have same : u m.1 = v m.1 := by
        cases a : u m.1 <;> cases b : v m.1 <;> cases c : m.2 <;> simp_all
      obtain ⟨z,k,legal,atMark,le,r⟩ := ih here hit
      refine ⟨z,price F u v + k,legal,atMark,by omega,?_⟩
      intro t
      have first := rest_one gateEq e t
      simp [toll,same] at first
      exact first.trans (r t)

private theorem transfer (gateEq : d.cnf = gate F m) (legal : models F x) (hit : x m.1 = m.2) :
    Flips d (pack x false false) (pack x true true) 16 := by
  have f : models d.cnf (pack x false false) := by rw [gateEq,models_gate,resting]; exact legal
  have g : models d.cnf (pack x false true) := by rw [gateEq,models_gate,passage]; exact ⟨legal,hit⟩
  have h : models d.cnf (pack x true true) := by rw [gateEq,models_gate,resting]; exact legal
  have step8 {u v} (a : models d.cnf u) (b : models d.cnf v) (i : Bool)
      (ne : u (.inr i) ≠ v (.inr i)) (same : ∀ j, j ≠ .inr i → u j = v j) : Flips d u v 8 := by
    have eq := cost_eq_charge d a b ne same
    rw [gateEq, gate_charge_new] at eq
    rw [← eq]
    exact .single ⟨a,b,_,ne,same⟩
  refine (step8 f g true (by simp [pack]) ?_).trans (step8 g h false (by simp [pack]) ?_)
  all_goals
    rintro (j|j) hj
    · rfl
    · cases j <;> first | rfl | exact (hj rfl).elim

theorem marked_upper (gateEq : d.cnf = gate F m)
    (p : Original F x y n) (start : x m.1 ≠ m.2) (hit : y m.1 = m.2) :
    ∃ k, Flips d (pack x false false) (pack x true true) k ∧ k ≤ 2*n + 18 := by
  obtain ⟨z,k,legal,atMark,le,r⟩ := first_hit gateEq p start hit
  exact ⟨_,(r false).trans ((transfer gateEq legal atMark).trans (reverse_flips (r true))),by omega⟩

theorem marked_budget (gateEq : d.cnf = gate F m) (start : x m.1 ≠ m.2) (bound : Nat) :
    (∃ k, Flips d (pack x false false) (pack x true true) k ∧ k ≤ bound) ↔
      ∃ y n, Original F x y n ∧ y m.1 = m.2 ∧ 2*n + 18 ≤ bound := by
  constructor
  · rintro ⟨k,p,le⟩
    obtain ⟨y,n,r,hit,lo⟩ := marked_lower gateEq start p
    exact ⟨y,n,r,hit,by omega⟩
  · rintro ⟨y,k,p,hit,le⟩
    obtain ⟨n,r,hi⟩ := marked_upper gateEq p start hit
    exact ⟨n,r,by omega⟩

end Bridge.Leaf
